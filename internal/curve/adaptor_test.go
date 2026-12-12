package curve

import "testing"

// adaptorCase pre-signs "test" with secret 3 under T = tG.
func adaptorCase(t *testing.T, secret scalar) ([66]byte, [67]byte, [133]byte) {
	t.Helper()

	s := ShakeProfile()
	_, pk := evenKey(scalar{3})
	tp, ok := mulBase(secret).compressed()
	if !ok {
		t.Fatal("adaptor point")
	}

	pre, ok := s.PreSign(scalar{3}.bytes(), []byte("test"), [32]byte{1}, tp)
	if !ok || !s.PreVerify(pk, []byte("test"), tp, pre) {
		t.Fatal("pre-sign")
	}

	return pk, tp, pre
}

// TestAdaptorParity finds both nonce parities and checks completion and
// extraction in each, since the sign of t differs between them.
func TestAdaptorParity(t *testing.T) {
	s := ShakeProfile()
	seen := [2]bool{}
	for v := uint64(2); v < 40 && !(seen[0] && seen[1]); v++ {
		secret := scalar{v}
		pk, tp, pre := adaptorCase(t, secret)
		seen[pre[0]-2] = true

		sig, ok := Adapt(pre, secret.bytes())
		if !ok || !s.Verify(pk, []byte("test"), sig) {
			t.Fatalf("completion with parity %d", pre[0])
		}
		got, ok := Extract(pre, sig, tp)
		if !ok || got != secret.bytes() {
			t.Fatalf("extraction with parity %d", pre[0])
		}

		// Adding t without the parity sign must fail exactly when R is odd.
		plain := signature([66]byte(pre[1:67]), z(pre).add(secret))
		if s.Verify(pk, []byte("test"), plain) != (pre[0] == 2) {
			t.Fatalf("parity sign with prefix %d", pre[0])
		}
	}
	if !seen[0] || !seen[1] {
		t.Fatal("missing a nonce parity")
	}
}

func z(pre [133]byte) scalar {
	v, _ := parseScalar([66]byte(pre[67:]))
	return v
}

// TestPreSignRejects covers the secret and adaptor point checks.
func TestPreSignRejects(t *testing.T) {
	s := ShakeProfile()
	tp, _ := mulBase(scalar{7}).compressed()
	for _, bad := range [][66]byte{{}, order().bytes(), prime().bytes()} {
		if _, ok := s.PreSign(bad, nil, [32]byte{}, tp); ok {
			t.Fatal("bad secret")
		}
	}

	prefix := tp
	prefix[0] = 4
	offCurve := tp
	for ValidPoint(offCurve) {
		offCurve[66]++
	}
	wide := [67]byte{2}
	pb := prime().bytes()
	copy(wide[1:], pb[:])
	for _, bad := range [][67]byte{{}, prefix, offCurve, wide} {
		if _, ok := s.PreSign(scalar{3}.bytes(), nil, [32]byte{}, bad); ok {
			t.Fatal("bad adaptor point")
		}
	}
}

// TestAdaptorNonce checks that the nonce derivation binds the adaptor
// point and differs from ordinary signing on the same inputs.
func TestAdaptorNonce(t *testing.T) {
	s := ShakeProfile()
	_, _, five := adaptorCase(t, scalar{5})
	_, _, seven := adaptorCase(t, scalar{7})
	sig, ok := s.Sign(scalar{3}.bytes(), []byte("test"), [32]byte{1})
	if !ok {
		t.Fatal("sign")
	}

	// Each pre-signature's nonce is R - T. Compare them as points.
	nonce := func(pre [133]byte, v uint64) point {
		r, _ := parsePoint([67]byte(pre[:67]))
		return r.add(mulBase(scalar{v}).neg())
	}
	a, b := nonce(five, 5), nonce(seven, 7)
	if a.equal(b) || a.equal(b.neg()) {
		t.Fatal("adaptor point not bound to the nonce")
	}
	signed, _ := lift([66]byte(sig[:66]), 0)
	if signed.equal(a) || signed.equal(a.neg()) {
		t.Fatal("pre-signature shares the signing nonce")
	}
}

// TestPreVerifyRejects changes each input of a valid pre-signature.
func TestPreVerifyRejects(t *testing.T) {
	s := ShakeProfile()
	pk, tp, pre := adaptorCase(t, scalar{7})
	msg := []byte("test")
	other, _ := mulBase(scalar{8}).compressed()
	if s.PreVerify(pk, nil, tp, pre) || s.PreVerify(pk, msg, other, pre) {
		t.Fatal("wrong message or adaptor point")
	}

	_, pk5 := evenKey(scalar{5})
	if s.PreVerify(pk5, msg, tp, pre) || s.PreVerify(prime().bytes(), msg, tp, pre) {
		t.Fatal("wrong or invalid key")
	}

	badPoint := tp
	badPoint[0] = 4
	if s.PreVerify(pk, msg, badPoint, pre) {
		t.Fatal("invalid adaptor encoding")
	}

	for _, i := range []int{0, 1, 33, 66, 67, 100, 132} {
		changed := pre
		changed[i] ^= 1
		if s.PreVerify(pk, msg, tp, changed) {
			t.Fatalf("changed byte %d", i)
		}
	}

	// This keeps the range check strict. Without it the response parses
	// as zero and the equation fails anyway, so the test does not isolate it.
	wide := pre
	n := order().bytes()
	copy(wide[67:], n[:])
	if s.PreVerify(pk, msg, tp, wide) {
		t.Fatal("response not below the order")
	}

	// With R = T the equation reduces to s'G = eP, which the key holder
	// can satisfy. The check on R - T must still reject it.
	d, _ := evenKey(scalar{3})
	same := [133]byte{}
	copy(same[:67], tp[:])
	e := s.challenge([66]byte(tp[1:]), pk, msg)
	ed := e.mul(d).bytes()
	copy(same[67:], ed[:])
	if s.PreVerify(pk, msg, tp, same) {
		t.Fatal("accepted R = T")
	}
}

// TestAdaptRejects covers each check on the completion inputs.
func TestAdaptRejects(t *testing.T) {
	_, _, pre := adaptorCase(t, scalar{7})
	for _, bad := range [][66]byte{{}, order().bytes()} {
		if _, ok := Adapt(pre, bad); ok {
			t.Fatal("bad secret")
		}
	}

	prefix := pre
	prefix[0] += 2
	wide := pre
	n := order().bytes()
	copy(wide[67:], n[:])
	for _, bad := range [][133]byte{prefix, wide} {
		if _, ok := Adapt(bad, scalar{7}.bytes()); ok {
			t.Fatal("bad pre-signature")
		}
	}
}

// TestExtractRejects covers each check on the extraction inputs.
func TestExtractRejects(t *testing.T) {
	s := ShakeProfile()
	_, tp, pre := adaptorCase(t, scalar{7})
	sig, ok := Adapt(pre, scalar{7}.bytes())
	if !ok {
		t.Fatal("adapt")
	}

	other, _ := mulBase(scalar{8}).compressed()
	if _, ok := Extract(pre, sig, other); ok {
		t.Fatal("wrong adaptor point")
	}

	// A signature with an unrelated nonce must not yield a secret.
	plain, _ := s.Sign(scalar{3}.bytes(), []byte("test"), [32]byte{1})
	if _, ok := Extract(pre, plain, tp); ok {
		t.Fatal("unrelated signature")
	}

	// The same response as the pre-signature gives a zero difference.
	zero := signature([66]byte(pre[1:67]), z(pre))
	if _, ok := Extract(pre, zero, tp); ok {
		t.Fatal("zero difference")
	}

	// Keep the low bit of the prefix so only the prefix check can reject.
	prefix := pre
	prefix[0] += 2
	wide := pre
	n := order().bytes()
	copy(wide[67:], n[:])
	for _, bad := range [][133]byte{prefix, wide} {
		if _, ok := Extract(bad, sig, tp); ok {
			t.Fatal("bad pre-signature")
		}
	}
	// The right response under another nonce coordinate.
	moved := sig
	moved[40] ^= 1
	if _, ok := Extract(pre, moved, tp); ok {
		t.Fatal("nonce coordinate mismatch")
	}
	if _, ok := Extract(pre, signature([66]byte(sig[:66]), order()), tp); ok {
		t.Fatal("response not below the order")
	}

	// Without the range checks, S(n) would parse as zero. Choose the other
	// response so that a zero would extract the true secret.
	secret := scalar{7}
	signedT := secret.choose(secret.neg(), uint64(pre[0]&1))
	if _, ok := Extract(wide, signature([66]byte(pre[1:67]), signedT), tp); ok {
		t.Fatal("pre-signature response not below the order")
	}
	minus := pre
	mb := signedT.neg().bytes()
	copy(minus[67:], mb[:])
	if _, ok := Extract(minus, signature([66]byte(pre[1:67]), order()), tp); ok {
		t.Fatal("signature response not below the order")
	}
}

// TestAdaptVerified covers both nonce parities and each check.
func TestAdaptVerified(t *testing.T) {
	s := ShakeProfile()
	msg := []byte("test")
	seen := [2]bool{}
	for v := uint64(2); v < 40 && !(seen[0] && seen[1]); v++ {
		secret := scalar{v}
		pk, tp, pre := adaptorCase(t, secret)
		seen[pre[0]-2] = true

		want, _ := Adapt(pre, secret.bytes())
		got, ok := s.AdaptVerified(pk, msg, tp, pre, secret.bytes())
		if !ok || got != want || !s.Verify(pk, msg, got) {
			t.Fatalf("checked completion with parity %d", pre[0])
		}
	}
	if !seen[0] || !seen[1] {
		t.Fatal("missing a nonce parity")
	}

	pk, tp, pre := adaptorCase(t, scalar{7})
	_, pk5 := evenKey(scalar{5})
	other, _ := mulBase(scalar{8}).compressed()
	changed := pre
	changed[100] ^= 1
	for name, c := range map[string]struct {
		pk  [66]byte
		msg []byte
		tp  [67]byte
		pre [133]byte
		t   scalar
	}{
		"wrong secret":  {pk, msg, tp, pre, scalar{8}},
		"wrong key":     {pk5, msg, tp, pre, scalar{7}},
		"wrong message": {pk, nil, tp, pre, scalar{7}},
		"tampered":      {pk, msg, tp, changed, scalar{7}},
	} {
		if _, ok := s.AdaptVerified(c.pk, c.msg, c.tp, c.pre, c.t.bytes()); ok {
			t.Fatal(name)
		}
	}

	// A pre-signature made under 8G completes with 8 to a valid signature.
	// Only the check against T rejects it when the caller expects 7G.
	_, _, eight := adaptorCase(t, scalar{8})
	if sig, ok := Adapt(eight, scalar{8}.bytes()); !ok || !s.Verify(pk, msg, sig) {
		t.Fatal("completion under 8G")
	}
	if _, ok := s.AdaptVerified(pk, msg, tp, eight, scalar{8}.bytes()); ok {
		t.Fatal("wrong adaptor point")
	}
	if _, ok := s.AdaptVerified(pk, msg, other, pre, scalar{7}.bytes()); ok {
		t.Fatal("wrong adaptor point for the secret")
	}
}
