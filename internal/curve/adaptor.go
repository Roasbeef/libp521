package curve

// A pre-signature carries pack(kG + T) and the response k + ed.
// Completion adds t to the response for either parity of kG + T.

// PreSign derives the nonce from the masked secret, the key, the adaptor
// point and the message under its own tag, so a signature and a
// pre-signature never share the nonce derivation. The result is checked
// with PreVerify before it is returned.
func (s Profile) PreSign(secret [66]byte, msg []byte, aux [32]byte,
	adaptor [66]byte) ([132]byte, bool) {

	d, ok := parseScalar(secret)
	t, valid := parsePacked(adaptor)
	if !ok || !valid || d == (scalar{}) {
		return [132]byte{}, false
	}

	pk := signingKey(d)
	db := d.bytes()
	mask := s.Expand(66, "schnorr/aux", aux[:])
	for i := range db {
		db[i] ^= mask[i]
	}

	k := s.hashScalar("schnorr/adaptor/nonce", db[:], pk[:], adaptor[:], msg)
	if k == (scalar{}) {
		return [132]byte{}, false
	}

	r, finite := mulBase(k).add(t).packed()
	if !finite {
		return [132]byte{}, false
	}
	pre := signature(r, k.add(s.challenge(r, pk, msg).mul(d)))
	if !s.PreVerify(pk, msg, adaptor, pre) {
		return [132]byte{}, false
	}

	return pre, true
}

// PreVerify accepts when s'G - eP equals R - T.
// It rejects R = T, since an honest signer never produces a zero nonce.
func (s Profile) PreVerify(pk [66]byte, msg []byte, adaptor [66]byte,
	pre [132]byte) bool {

	p, ok := parsePacked(pk)
	if !ok {
		return false
	}

	t, ok := parsePacked(adaptor)
	if !ok {
		return false
	}

	r, ok := parsePacked([66]byte(pre[:66]))
	if !ok {
		return false
	}

	z, ok := parseScalar([66]byte(pre[66:]))
	if !ok {
		return false
	}

	nonce := r.add(t.neg())
	if nonce.isInfinity() {
		return false
	}

	e := s.challenge([66]byte(pre[:66]), pk, msg)
	return mulBase(z).add(p.mulChallenge(e).neg()).equal(nonce)
}

// Adapt adds the secret. A pre-signature verified for T = tG then yields
// a signature that Verify accepts.
func Adapt(pre [132]byte, secret [66]byte) ([132]byte, bool) {
	z, ok := parseScalar([66]byte(pre[66:]))
	t, valid := parseScalar(secret)
	if !ok || !valid || t == (scalar{}) || !ValidPacked([66]byte(pre[:66])) {
		return [132]byte{}, false
	}

	return signature([66]byte(pre[:66]), z.add(t)), true
}

// Extract recovers t from a pre-signature and the signature completed
// from it, and returns it only if tG is the adaptor point.
func Extract(pre [132]byte, sig [132]byte, adaptor [66]byte) ([66]byte, bool) {
	z, ok := parseScalar([66]byte(pre[66:]))
	s, valid := parseScalar([66]byte(sig[66:]))
	if !ok || !valid || !ValidPacked([66]byte(pre[:66])) ||
		[66]byte(pre[:66]) != [66]byte(sig[:66]) {

		return [66]byte{}, false
	}

	t := s.add(z.neg())

	// A zero difference gives infinity, which has no packed encoding.
	c, ok := mulBase(t).packed()
	if !ok || c != adaptor {
		return [66]byte{}, false
	}

	return t.bytes(), true
}

// AdaptVerified completes the pre-signature only with the secret of the
// adaptor point and returns the result only if Verify accepts it, as Sign
// checks its own output. Checking tG = T first means a pre-signature made
// under another adaptor point cannot be completed here, even when the
// result would verify. Reject R = T as PreVerify does. Together with
// Verify this implies the pre-verification equation.
func (s Profile) AdaptVerified(pk [66]byte, msg []byte, adaptor [66]byte,
	pre [132]byte, secret [66]byte) ([132]byte, bool) {

	t, ok := parseScalar(secret)
	c, valid := mulBase(t).packed()
	if !ok || !valid || c != adaptor || [66]byte(pre[:66]) == adaptor {
		return [132]byte{}, false
	}

	sig, ok := Adapt(pre, secret)
	if !ok || !s.Verify(pk, msg, sig) {
		return [132]byte{}, false
	}

	return sig, true
}
