package schnorr

import (
	"bytes"
	"encoding/hex"
	"os"
	"strings"
	"testing"

	"github.com/roasbeef/libp521"
)

func adaptorKeys(t *testing.T, v byte) (*p521.PrivateKey, *p521.PublicKey) {
	t.Helper()

	b := [66]byte{65: v}
	priv, pub := p521.PrivKeyFromBytes(b[:])
	if priv == nil {
		t.Fatal("invalid test key")
	}

	return priv, pub
}

// TestAdaptorVectors replays testdata/short256/adaptor.txt, which the Lean draft
// generates. Secret 3 pre-signs "libp521" with auxiliary integer 4 under
// adaptor secrets 9 and 7. The nonce point R has even y for the first and
// odd y for the second.
func TestAdaptorVectors(t *testing.T) {
	data, err := os.ReadFile("../testdata/short256/adaptor.txt")
	if err != nil {
		t.Fatal(err)
	}

	values := make(map[string][]byte)
	for _, line := range strings.Split(strings.TrimSpace(string(data)), "\n") {
		name, value, _ := strings.Cut(line, " ")
		values[name], err = hex.DecodeString(value)
		if err != nil {
			t.Fatal(err)
		}
	}

	priv, pub := adaptorKeys(t, 3)
	if !bytes.Equal(SerializePubKey(pub), values["public"]) {
		t.Fatal("public key mismatch")
	}

	msg := []byte("libp521")
	aux := [32]byte{31: 4}
	for label, v := range map[string]byte{"even": 9, "odd": 7} {
		secret, adaptor := adaptorKeys(t, v)
		if !bytes.Equal(adaptor.SerializePacked(), values[label+".adaptor"]) {
			t.Fatalf("%s adaptor point mismatch", label)
		}

		pre, err := PreSign(priv, msg, adaptor, CustomNonce(aux))
		if err != nil {
			t.Fatal(err)
		}
		want := values[label+".presignature"]
		if !bytes.Equal(pre.Serialize(), want) {
			t.Fatalf("%s pre-signature mismatch", label)
		}
		if want[0]>>7 != map[string]byte{"even": 0, "odd": 1}[label] {
			t.Fatalf("%s vector has the wrong nonce parity", label)
		}

		parsed, err := ParsePreSignature(want)
		if err != nil || !parsed.Verify(msg, pub, adaptor) {
			t.Fatalf("%s pre-signature rejected", label)
		}

		sig, err := parsed.Adapt(secret)
		if err != nil || !bytes.Equal(sig.Serialize(), values[label+".signature"]) {
			t.Fatalf("%s completed signature mismatch", label)
		}

		// The completed signature passes the unchanged verifier.
		wire, err := ParseSignature(values[label+".signature"])
		if err != nil || !wire.Verify(msg, pub) {
			t.Fatalf("%s completed signature rejected", label)
		}

		got, err := parsed.Extract(wire, adaptor)
		if err != nil || !bytes.Equal(got.Serialize(), values[label+".secret"]) {
			t.Fatalf("%s extraction mismatch", label)
		}
	}
}

// TestAdaptorRoundTrip runs pre-sign, verify, adapt, verify and extract
// over several keys, secrets and messages.
func TestAdaptorRoundTrip(t *testing.T) {
	for _, k := range []byte{1, 3, 200} {
		priv, pub := adaptorKeys(t, k)
		for _, v := range []byte{1, 2, 3, 4, 5, 7, 11, 254} {
			secret, adaptor := adaptorKeys(t, v)
			for _, msg := range [][]byte{nil, []byte("a"), bytes.Repeat([]byte{9}, 100)} {
				pre, err := PreSign(priv, msg, adaptor)
				if err != nil || !pre.Verify(msg, pub, adaptor) {
					t.Fatal("pre-sign")
				}

				sig, err := pre.Adapt(secret)
				if err != nil || !sig.Verify(msg, pub) {
					t.Fatal("completed signature rejected")
				}
				if len(sig.Serialize()) != SignatureSize {
					t.Fatal("completed signature size")
				}

				got, err := pre.Extract(sig, adaptor)
				if err != nil || !bytes.Equal(got.Serialize(), secret.Serialize()) {
					t.Fatal("extraction")
				}
			}
		}
	}
}

// TestAdaptorMisuse checks the failures a channel peer could cause or hit.
func TestAdaptorMisuse(t *testing.T) {
	priv, pub := adaptorKeys(t, 3)
	secret, adaptor := adaptorKeys(t, 7)
	wrongSecret, wrongAdaptor := adaptorKeys(t, 8)
	msg := []byte("commitment")

	pre, err := PreSign(priv, msg, adaptor)
	if err != nil {
		t.Fatal(err)
	}

	// Wrong secret: the result fails Verify and yields no secret.
	bad, err := pre.Adapt(wrongSecret)
	if err != nil {
		t.Fatal(err)
	}
	if bad.Verify(msg, pub) {
		t.Fatal("completion with the wrong secret verified")
	}
	if _, err := pre.Extract(bad, adaptor); err == nil {
		t.Fatal("extraction from a wrong completion")
	}

	// Cross-message: neither the pre-signature nor its completion moves.
	sig, err := pre.Adapt(secret)
	if err != nil {
		t.Fatal(err)
	}
	if pre.Verify([]byte("other"), pub, adaptor) || sig.Verify([]byte("other"), pub) {
		t.Fatal("cross-message acceptance")
	}

	// Wrong adaptor point or key.
	_, pub5 := adaptorKeys(t, 5)
	if pre.Verify(msg, pub, wrongAdaptor) || pre.Verify(msg, pub5, adaptor) {
		t.Fatal("wrong adaptor point or key accepted")
	}
	if _, err := pre.Extract(sig, wrongAdaptor); err == nil {
		t.Fatal("extraction against the wrong adaptor point")
	}

	// Wrong parity: flipping the parity bit still parses, as the negated point,
	// but neither verifies nor completes.
	flipped := pre.Serialize()
	flipped[0] ^= 0x80
	parity, err := ParsePreSignature(flipped)
	if err != nil {
		t.Fatal(err)
	}
	if parity.Verify(msg, pub, adaptor) {
		t.Fatal("flipped parity verified")
	}
	if out, err := parity.Adapt(secret); err != nil || out.Verify(msg, pub) {
		t.Fatal("flipped parity completed")
	}

	// Tampered pre-signature bytes.
	for _, i := range []int{1, 40, 66, 67, 131} {
		changed := pre.Serialize()
		changed[i] ^= 1
		if p, err := ParsePreSignature(changed); err == nil && p.Verify(msg, pub, adaptor) {
			t.Fatalf("tampered byte %d verified", i)
		}
	}

	// An ordinary signature on the same message reveals nothing.
	plain, err := Sign(priv, msg)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := pre.Extract(plain, adaptor); err == nil {
		t.Fatal("extraction from an ordinary signature")
	}
	if bytes.Equal(plain.Serialize()[:66], pre.Serialize()[:66]) {
		t.Fatal("pre-signature shares the signing nonce")
	}

	// Missing inputs.
	var none *PreSignature
	if none.Verify(msg, pub, adaptor) || pre.Verify(msg, nil, adaptor) ||
		pre.Verify(msg, pub, nil) {

		t.Fatal("nil input verified")
	}
	if _, err := PreSign(nil, msg, adaptor); err == nil {
		t.Fatal("nil key")
	}
	if _, err := PreSign(priv, msg, nil); err == nil {
		t.Fatal("nil adaptor point")
	}
	if _, err := pre.Adapt(nil); err == nil {
		t.Fatal("nil secret")
	}
	if _, err := none.Adapt(secret); err == nil {
		t.Fatal("nil pre-signature")
	}
	if _, err := pre.Extract(nil, adaptor); err == nil {
		t.Fatal("nil signature")
	}
	if _, err := pre.Extract(sig, nil); err == nil {
		t.Fatal("nil adaptor point")
	}
	if _, err := none.Extract(sig, adaptor); err == nil {
		t.Fatal("nil pre-signature")
	}
}

// TestParsePreSignature covers each decoding rule.
func TestParsePreSignature(t *testing.T) {
	priv, _ := adaptorKeys(t, 3)
	_, adaptor := adaptorKeys(t, 7)
	pre, err := PreSign(priv, nil, adaptor)
	if err != nil {
		t.Fatal(err)
	}
	good := pre.Serialize()

	prefix := bytes.Clone(good)
	prefix[0] = 4
	offCurve := bytes.Clone(good)
	for {
		offCurve[65]++
		if _, err := p521.ParsePacked(offCurve[:66]); err != nil {
			break
		}
	}
	wide := bytes.Clone(good)
	copy(wide[66:], bytes.Repeat([]byte{0xff}, 66))

	for _, bad := range [][]byte{good[:131], append(bytes.Clone(good), 0), prefix,
		offCurve, wide} {

		if _, err := ParsePreSignature(bad); err == nil {
			t.Fatal("invalid pre-signature parsed")
		}
	}
	if _, err := ParsePreSignature(good); err != nil {
		t.Fatal(err)
	}
}

// TestAdaptVerified checks the self-verifying completion through the API.
func TestAdaptVerified(t *testing.T) {
	priv, pub := adaptorKeys(t, 3)
	msg := []byte("commitment")
	parities := map[byte]bool{}
	for _, v := range []byte{1, 2, 3, 4, 5, 7, 11, 254} {
		secret, adaptor := adaptorKeys(t, v)
		pre, err := PreSign(priv, msg, adaptor)
		if err != nil {
			t.Fatal(err)
		}
		parities[pre.Serialize()[0]>>7] = true

		sig, err := pre.AdaptVerified(secret, msg, pub, adaptor)
		want, _ := pre.Adapt(secret)
		if err != nil || !sig.IsEqual(want) || !sig.Verify(msg, pub) {
			t.Fatal("checked completion")
		}
	}
	if !parities[0] || !parities[1] {
		t.Fatal("missing a nonce parity")
	}

	secret, adaptor := adaptorKeys(t, 7)
	wrongSecret, wrongAdaptor := adaptorKeys(t, 8)
	_, pub5 := adaptorKeys(t, 5)
	pre, err := PreSign(priv, msg, adaptor)
	if err != nil {
		t.Fatal(err)
	}
	tampered := pre.Serialize()
	tampered[100] ^= 1
	bad, err := ParsePreSignature(tampered)
	if err != nil {
		t.Fatal(err)
	}

	var none *PreSignature
	for name, f := range map[string]func() (*Signature, error){
		"wrong secret":  func() (*Signature, error) { return pre.AdaptVerified(wrongSecret, msg, pub, adaptor) },
		"wrong point":   func() (*Signature, error) { return pre.AdaptVerified(secret, msg, pub, wrongAdaptor) },
		"wrong key":     func() (*Signature, error) { return pre.AdaptVerified(secret, msg, pub5, adaptor) },
		"wrong message": func() (*Signature, error) { return pre.AdaptVerified(secret, nil, pub, adaptor) },
		"tampered":      func() (*Signature, error) { return bad.AdaptVerified(secret, msg, pub, adaptor) },
		"nil pre":       func() (*Signature, error) { return none.AdaptVerified(secret, msg, pub, adaptor) },
		"nil secret":    func() (*Signature, error) { return pre.AdaptVerified(nil, msg, pub, adaptor) },
		"nil key":       func() (*Signature, error) { return pre.AdaptVerified(secret, msg, nil, adaptor) },
		"nil point":     func() (*Signature, error) { return pre.AdaptVerified(secret, msg, pub, nil) },
	} {
		if sig, err := f(); err == nil || sig != nil {
			t.Fatal(name)
		}
	}
}
