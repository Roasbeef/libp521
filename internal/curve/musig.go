package curve

import "sync/atomic"

// A SigningGroup fixes the ordered roster and expansion profile.
// Bind supplies the message used for signing and verification.
type SigningGroup struct {
	suite   Profile
	keys    [][66]byte
	weights []scalar
	list    [64]byte
	pk      [66]byte
	message []byte
	tweak   scalar
}

type PublicNonce struct{ First, Second [66]byte }
type round struct {
	b, e scalar
	r    [66]byte
}

// Group requires distinct packed keys. The second coefficient is one.
// The aggregate keeps its actual sign, so the weights never need adjustment.
func (s Profile) Group(keys [][66]byte, msg []byte) (SigningGroup, bool) {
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
		p, ok := parsePacked(key)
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

	pk, finite := sum.packed()
	if !finite {
		return SigningGroup{}, false
	}

	return SigningGroup{
		suite: s, keys: append([][66]byte(nil), keys...),
		weights: weights, list: l, pk: pk,
		message: append([]byte(nil), msg...),
	}, true
}

// ApplyTweak updates the key used for nonce generation and the challenge.
// Keep the original roster weights so each share still verifies against
// its signer's public key. Combine adds the public correction once.
func (g SigningGroup) ApplyTweak(buf [66]byte) (SigningGroup, bool) {
	t, valid := parseScalar(buf)
	q, ok := parsePacked(g.pk)
	if !valid || !ok {
		return SigningGroup{}, false
	}

	pk, finite := q.add(mulBase(t)).packed()
	if !finite {
		return SigningGroup{}, false
	}

	g.pk = pk
	g.tweak = g.tweak.add(t)
	return g, true
}

func (g SigningGroup) session(nonces []PublicNonce) (round, bool) {
	if len(nonces) != len(g.keys) {
		return round{}, false
	}

	a, c := infinity(), infinity()
	for _, n := range nonces {
		u, ok := parsePacked(n.First)
		v, valid := parsePacked(n.Second)
		if !ok || !valid {
			return round{}, false
		}
		a, c = a.add(u), c.add(v)
	}

	aa, ok := a.packed()
	cc, valid := c.packed()
	if !ok || !valid {
		return round{}, false
	}

	b := g.suite.hashScalar("musig/binding", aa[:], cc[:], g.pk[:], g.message)
	sum := a.add(c.mul(b))
	r, finite := sum.packed()
	if !finite {
		return round{}, false
	}

	return round{b, g.suite.challenge(r, g.pk, g.message), r}, true
}

func (g SigningGroup) checkPartial(i int, n PublicNonce, z scalar, t round) bool {
	p, ok := parsePacked(g.keys[i])
	a, first := parsePacked(n.First)
	c, second := parsePacked(n.Second)
	if !ok || !first || !second {
		return false
	}

	r := a.add(c.mul(t.b))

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

	pk, valid := mulBase(d).packed()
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
	a, first := mulBase(k1).packed()
	c, second := mulBase(k2).packed()
	if !first || !second {
		return PublicNonce{}, nil, false
	}

	own := PublicNonce{a, c}
	return own, g.signOnce(i, d, k1, k2, own, preprocess), true
}

// signOnce binds both nonce generation paths to one roster and slot.
// Copies of the returned closure share the consumption flag.
func (g SigningGroup) signOnce(i int, d, k1, k2 scalar, own PublicNonce,
	preprocess bool) func([]PublicNonce, []byte) ([66]byte, bool) {

	var used atomic.Bool
	return func(nonces []PublicNonce, msg []byte) ([66]byte, bool) {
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

}

func partial(k1, k2, d, weight scalar, t round) scalar {
	k := k1.add(t.b.mul(k2))
	return k.add(t.e.mul(weight).mul(d))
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

	// The shares account for Q. Verification under Q + tweak*G also
	// needs e*tweak in the response, regardless of the key's parity.
	sum = sum.add(t.e.mul(g.tweak))
	sig := signature(t.r, sum)
	if !g.suite.Verify(g.pk, g.message, sig) {
		return [132]byte{}, false
	}

	return sig, true
}
