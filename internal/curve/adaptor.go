package curve

// An adaptor pre-signature is C(R) || S(s') with R = k'G + T. It keeps the
// parity of R because completion and extraction both depend on it.

// preSignature encodes the carried nonce point and the response.
func preSignature(r point, z scalar) (pre [133]byte, ok bool) {
	c, ok := r.compressed()
	if !ok {
		return pre, false
	}

	copy(pre[:67], c[:])
	b := z.bytes()
	copy(pre[67:], b[:])
	return pre, true
}

// PreSign derives the nonce from the masked secret, the key, the adaptor
// point and the message under its own tag, so a signature and a
// pre-signature never share the nonce derivation. The result is checked
// with PreVerify before it is returned.
func (s Profile) PreSign(secret [66]byte, msg []byte, aux [32]byte,
	adaptor [67]byte) ([133]byte, bool) {

	d, ok := parseScalar(secret)
	t, valid := parsePoint(adaptor)
	if !ok || !valid || d == (scalar{}) {
		return [133]byte{}, false
	}

	d, pk := evenKey(d)
	db := d.bytes()
	mask := s.Expand(66, "schnorr/aux", aux[:])
	for i := range db {
		db[i] ^= mask[i]
	}

	k := s.hashScalar("schnorr/adaptor/nonce", db[:], pk[:], adaptor[:], msg)
	if k == (scalar{}) {
		return [133]byte{}, false
	}

	// If R is infinity, preSignature fails to encode it.
	r := mulBase(k).add(t)
	x, y := r.affine()
	k = k.choose(k.neg(), y[0]&1)
	pre, ok := preSignature(r, k.add(s.challenge(x.bytes(), pk, msg).mul(d)))
	if !ok || !s.PreVerify(pk, msg, adaptor, pre) {
		return [133]byte{}, false
	}

	return pre, true
}

// PreVerify accepts when s'G - eP equals R - T, negated when R has odd y.
// It rejects R = T, since an honest signer never produces a zero nonce.
func (s Profile) PreVerify(pk [66]byte, msg []byte, adaptor [67]byte,
	pre [133]byte) bool {

	p, ok := lift(pk, 0)
	if !ok {
		return false
	}

	t, ok := parsePoint(adaptor)
	if !ok {
		return false
	}

	r, ok := parsePoint([67]byte(pre[:67]))
	if !ok {
		return false
	}

	z, ok := parseScalar([66]byte(pre[67:]))
	if !ok {
		return false
	}

	nonce := r.add(t.neg())
	if nonce.isInfinity() {
		return false
	}

	nonce = nonce.choose(nonce.neg(), uint64(pre[0]&1))
	e := s.challenge([66]byte(pre[1:67]), pk, msg)
	return mulBase(z).add(p.mul(e).neg()).equal(nonce)
}

// Adapt adds the secret, negated when R has odd y. A pre-signature that
// passes PreVerify for T = tG then yields a signature that Verify accepts.
func Adapt(pre [133]byte, secret [66]byte) ([132]byte, bool) {
	z, ok := parseScalar([66]byte(pre[67:]))
	t, valid := parseScalar(secret)
	if !ok || !valid || t == (scalar{}) || (pre[0] != 2 && pre[0] != 3) {
		return [132]byte{}, false
	}

	t = t.choose(t.neg(), uint64(pre[0]&1))
	return signature([66]byte(pre[1:67]), z.add(t)), true
}

// Extract recovers t from a pre-signature and the signature completed
// from it, and returns it only if tG is the adaptor point.
func Extract(pre [133]byte, sig [132]byte, adaptor [67]byte) ([66]byte, bool) {
	z, ok := parseScalar([66]byte(pre[67:]))
	s, valid := parseScalar([66]byte(sig[66:]))
	if !ok || !valid || (pre[0] != 2 && pre[0] != 3) ||
		[66]byte(pre[1:67]) != [66]byte(sig[:66]) {

		return [66]byte{}, false
	}

	t := s.add(z.neg())
	// A zero difference gives infinity, which has no compressed encoding.
	t = t.choose(t.neg(), uint64(pre[0]&1))
	c, ok := mulBase(t).compressed()
	if !ok || c != adaptor {
		return [66]byte{}, false
	}

	return t.bytes(), true
}

// AdaptVerified completes the pre-signature only with the secret of the
// adaptor point and returns the result only if Verify accepts it, as Sign
// checks its own output. Checking tG = T first means a pre-signature made
// under another adaptor point cannot be completed here, even when the
// result would verify. Together with Verify this implies the
// pre-verification equation, so PreVerify is not repeated.
func (s Profile) AdaptVerified(pk [66]byte, msg []byte, adaptor [67]byte,
	pre [133]byte, secret [66]byte) ([132]byte, bool) {

	t, ok := parseScalar(secret)
	c, valid := mulBase(t).compressed()
	if !ok || !valid || c != adaptor {
		return [132]byte{}, false
	}

	sig, ok := Adapt(pre, secret)
	if !ok || !s.Verify(pk, msg, sig) {
		return [132]byte{}, false
	}

	return sig, true
}
