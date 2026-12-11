package p521

import "sync/atomic"

// A signingGroup fixes the ordered roster, message and expansion profile
// before any signer publishes a nonce.
type signingGroup struct {
	suite   profile
	keys    [][67]byte
	weights []scalar
	list    [64]byte
	pk      [66]byte
	message []byte
}

type publicNonce struct{ first, second [67]byte }
type round struct {
	b, e scalar
	r    [66]byte
	odd  uint64
}

// group requires distinct compressed keys. The second coefficient is one.
// Folding the key parity into each weight gives an even aggregate key.
func (s profile) group(keys [][67]byte, msg []byte) (signingGroup, bool) {
	if len(keys) < 2 {
		return signingGroup{}, false
	}
	var roster []byte
	for i, key := range keys {
		for j := 0; j < i; j++ {
			if keys[j] == key {
				return signingGroup{}, false
			}
		}
		roster = append(roster, key[:]...)
	}
	l := [64]byte(s.derive(64, "musig/list", roster))
	weights := make([]scalar, len(keys))
	sum := infinity()
	for i, key := range keys {
		p, ok := parsePoint(key)
		if !ok {
			return signingGroup{}, false
		}
		a := scalar{1}
		if i != 1 {
			a = s.hashScalar("musig/weight", l[:], key[:])
		}
		if a == (scalar{}) {
			return signingGroup{}, false
		}
		weights[i] = a
		sum = sum.add(p.mul(a))
	}
	if sum.isInfinity() {
		return signingGroup{}, false
	}
	x, y := sum.affine()
	for i, a := range weights {
		weights[i] = a.choose(a.neg(), y[0]&1)
	}
	return signingGroup{s, append([][67]byte(nil), keys...), weights, l, x.bytes(), append([]byte(nil), msg...)}, true
}

func (g signingGroup) session(nonces []publicNonce) (round, bool) {
	if len(nonces) != len(g.keys) {
		return round{}, false
	}
	a, c := infinity(), infinity()
	for _, n := range nonces {
		u, ok := parsePoint(n.first)
		v, valid := parsePoint(n.second)
		if !ok || !valid {
			return round{}, false
		}
		a, c = a.add(u), c.add(v)
	}
	aa, ok := a.compressed()
	cc, valid := c.compressed()
	if !ok || !valid {
		return round{}, false
	}
	b := g.suite.hashScalar("musig/binding", aa[:], cc[:], g.pk[:], g.message)
	sum := a.add(c.mul(b))
	if sum.isInfinity() {
		return round{}, false
	}
	x, y := sum.affine()
	r := x.bytes()
	return round{b, g.suite.challenge(r, g.pk, g.message), r, y[0] & 1}, true
}

func (g signingGroup) checkPartial(i int, n publicNonce, z scalar, t round) bool {
	p, ok := parsePoint(g.keys[i])
	a, first := parsePoint(n.first)
	c, second := parsePoint(n.second)
	if !ok || !first || !second {
		return false
	}
	r := a.add(c.mul(t.b))
	r = r.choose(r.neg(), t.odd)
	return basePoint().mul(z).equal(r.add(p.mul(t.e.mul(g.weights[i]))))
}

// start requires 32 fresh unpredictable bytes per call. The returned
// closure shares its consumption flag across copies, even on failure.
func (g signingGroup) start(i int, secret [66]byte, fresh [32]byte) (publicNonce, func([]publicNonce) ([66]byte, bool), bool) {
	d, ok := parseScalar(secret)
	if !ok || d == (scalar{}) || i < 0 || i >= len(g.keys) {
		return publicNonce{}, nil, false
	}
	pk, valid := basePoint().mul(d).compressed()
	if !valid || pk != g.keys[i] {
		return publicNonce{}, nil, false
	}
	k1 := g.suite.hashScalar("musig/nonce1", fresh[:], secret[:], pk[:], g.list[:], g.pk[:], g.message)
	k2 := g.suite.hashScalar("musig/nonce2", fresh[:], secret[:], pk[:], g.list[:], g.pk[:], g.message)
	a, first := basePoint().mul(k1).compressed()
	c, second := basePoint().mul(k2).compressed()
	if !first || !second {
		return publicNonce{}, nil, false
	}
	own := publicNonce{a, c}
	var used atomic.Bool
	finish := func(nonces []publicNonce) ([66]byte, bool) {
		if used.Swap(true) || len(nonces) != len(g.keys) || nonces[i] != own {
			return [66]byte{}, false
		}
		t, ok := g.session(nonces)
		if !ok {
			return [66]byte{}, false
		}
		z := partial(k1, k2, d, g.weights[i], t)
		if !g.checkPartial(i, own, z, t) {
			return [66]byte{}, false
		}
		return z.bytes(), true
	}
	return own, finish, true
}

func partial(k1, k2, d, weight scalar, t round) scalar {
	k := k1.add(t.b.mul(k2))
	return k.choose(k.neg(), t.odd).add(t.e.mul(weight).mul(d))
}

func (g signingGroup) combine(nonces []publicNonce, shares [][66]byte) ([132]byte, bool) {
	t, ok := g.session(nonces)
	if !ok || len(shares) != len(g.keys) {
		return [132]byte{}, false
	}
	var sum scalar
	for i, share := range shares {
		z, valid := parseScalar(share)
		if !valid || !g.checkPartial(i, nonces[i], z, t) {
			return [132]byte{}, false
		}
		sum = sum.add(z)
	}
	sig := signature(t.r, sum)
	if !g.suite.verify(g.pk, g.message, sig) {
		return [132]byte{}, false
	}
	return sig, true
}
