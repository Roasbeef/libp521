package curve

import "sync/atomic"

// A SigningGroup fixes the ordered roster and expansion profile.
// Bind supplies the message used for signing and verification.
type SigningGroup struct {
	suite   Profile
	keys    [][67]byte
	weights []scalar
	list    [64]byte
	pk      [66]byte
	message []byte
}

type PublicNonce struct{ First, Second [67]byte }
type round struct {
	b, e scalar
	r    [66]byte
	odd  uint64
}

// Group requires distinct compressed keys. The second coefficient is one.
// Folding the key parity into each weight gives an even aggregate key.
func (s Profile) Group(keys [][67]byte, msg []byte) (SigningGroup, bool) {
	if len(keys) < 2 {
		return SigningGroup{}, false
	}

	var roster []byte
	for i, key := range keys {
		for j := 0; j < i; j++ {
			if keys[j] == key {
				return SigningGroup{}, false
			}
		}
		roster = append(roster, key[:]...)
	}

	l := [64]byte(s.Expand(64, "musig/list", roster))
	weights := make([]scalar, len(keys))
	sum := infinity()
	for i, key := range keys {
		p, ok := parsePoint(key)
		if !ok {
			return SigningGroup{}, false
		}
		a := scalar{1}
		if i != 1 {
			a = s.hashScalar("musig/weight", l[:], key[:])
		}
		if a == (scalar{}) {
			return SigningGroup{}, false
		}
		weights[i] = a
		sum = sum.add(p.mul(a))
	}

	if sum.isInfinity() {
		return SigningGroup{}, false
	}

	x, y := sum.affine()
	for i, a := range weights {
		weights[i] = a.choose(a.neg(), y[0]&1)
	}

	return SigningGroup{
		suite: s, keys: append([][67]byte(nil), keys...),
		weights: weights, list: l, pk: x.bytes(),
		message: append([]byte(nil), msg...),
	}, true
}

func (g SigningGroup) session(nonces []PublicNonce) (round, bool) {
	if len(nonces) != len(g.keys) {
		return round{}, false
	}

	a, c := infinity(), infinity()
	for _, n := range nonces {
		u, ok := parsePoint(n.First)
		v, valid := parsePoint(n.Second)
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

func (g SigningGroup) checkPartial(i int, n PublicNonce, z scalar, t round) bool {
	p, ok := parsePoint(g.keys[i])
	a, first := parsePoint(n.First)
	c, second := parsePoint(n.Second)
	if !ok || !first || !second {
		return false
	}

	r := a.add(c.mul(t.b))
	r = r.choose(r.neg(), t.odd)
	return mulBase(z).equal(r.add(p.mul(t.e.mul(g.weights[i]))))
}

// Start requires 32 fresh unpredictable bytes per call. The returned
// closure shares its consumption flag across copies, even on failure.
func (g SigningGroup) Start(i int, secret [66]byte,
	fresh [32]byte, preprocess bool) (PublicNonce,
	func([]PublicNonce, []byte) ([66]byte, bool), bool) {

	d, ok := parseScalar(secret)
	if !ok || d == (scalar{}) || i < 0 || i >= len(g.keys) {
		return PublicNonce{}, nil, false
	}

	pk, valid := mulBase(d).compressed()
	if !valid || pk != g.keys[i] {
		return PublicNonce{}, nil, false
	}

	// An unknown message has its own domain. In particular, it differs
	// from a known message whose encoding happens to be empty.
	fields := [][]byte{fresh[:], secret[:], pk[:], g.list[:], g.pk[:]}
	tag := "musig/nonce"
	if preprocess {
		tag = "musig/pre/nonce"
	} else {
		fields = append(fields, g.message)
	}

	k1 := g.suite.hashScalar(tag+"1", fields...)
	k2 := g.suite.hashScalar(tag+"2", fields...)
	a, first := mulBase(k1).compressed()
	c, second := mulBase(k2).compressed()
	if !first || !second {
		return PublicNonce{}, nil, false
	}

	own := PublicNonce{a, c}
	var used atomic.Bool
	finish := func(nonces []PublicNonce, msg []byte) ([66]byte, bool) {
		if used.Swap(true) || len(nonces) != len(g.keys) || nonces[i] != own {
			return [66]byte{}, false
		}

		// Only the first caller can reach the message binding step.
		bound := g
		if preprocess {
			bound = g.Bind(msg)
		} else if string(msg) != string(g.message) {
			return [66]byte{}, false
		}

		t, ok := bound.session(nonces)
		if !ok {
			return [66]byte{}, false
		}
		z := partial(k1, k2, d, g.weights[i], t)
		if !bound.checkPartial(i, own, z, t) {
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

func (g SigningGroup) Combine(nonces []PublicNonce, shares [][66]byte) ([132]byte, bool) {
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
	if !g.suite.Verify(g.pk, g.message, sig) {
		return [132]byte{}, false
	}

	return sig, true
}
