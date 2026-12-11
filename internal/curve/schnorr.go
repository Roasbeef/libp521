package curve

// evenKey returns the scalar for the even lift of x(dG).
func evenKey(d scalar) (scalar, [66]byte) {
	x, y := basePoint().mul(d).affine()
	return d.choose(d.neg(), y[0]&1), x.bytes()
}

func (s profile) challenge(r, pk [66]byte, msg []byte) scalar {
	return s.hashScalar("schnorr/challenge", r[:], pk[:], msg)
}

func signature(r [66]byte, z scalar) (sig [132]byte) {
	copy(sig[:66], r[:])
	b := z.bytes()
	copy(sig[66:], b[:])
	return sig
}

// Sign masks the normalized secret before deriving the nonce. Verify the
// result against the same x-only key before releasing the signature.
func (s profile) Sign(secret [66]byte, msg []byte, aux [32]byte) ([132]byte, bool) {
	d, ok := parseScalar(secret)
	if !ok || d == (scalar{}) {
		return [132]byte{}, false
	}

	d, pk := evenKey(d)
	db := d.bytes()
	mask := s.derive(66, "schnorr/aux", aux[:])
	for i := range db {
		db[i] ^= mask[i]
	}

	k := s.hashScalar("schnorr/nonce", db[:], pk[:], msg)
	if k == (scalar{}) {
		return [132]byte{}, false
	}

	k, r := evenKey(k)
	sig := signature(r, k.add(s.challenge(r, pk, msg).mul(d)))
	if !s.Verify(pk, msg, sig) {
		return [132]byte{}, false
	}

	return sig, true
}

func (s profile) Verify(pk [66]byte, msg []byte, sig [132]byte) bool {
	p, ok := lift(pk, 0)
	if !ok {
		return false
	}

	r := [66]byte(sig[:66])
	if _, valid := decode(r); !valid {
		return false
	}

	z, ok := parseScalar([66]byte(sig[66:]))
	if !ok {
		return false
	}

	q := basePoint().mul(z).add(p.mul(s.challenge(r, pk, msg)).neg())
	if q.isInfinity() {
		return false
	}

	x, y := q.affine()
	return y[0]&1 == 0 && x.bytes() == r
}
