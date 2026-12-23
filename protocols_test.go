package p521_test

import (
	"bytes"
	"encoding/hex"
	"os"
	"strings"
	"testing"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/bip32"
	"github.com/roasbeef/libp521/schnorr"
	"github.com/roasbeef/libp521/schnorr/musig2"
)

func check(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}

func signer(t *testing.T, v byte) *p521.PrivateKey {
	t.Helper()
	b := [66]byte{65: v}
	k, err := p521.NewPrivateKey(bytes.NewReader(b[:]))
	check(t, err)
	return k
}

func TestOracle(t *testing.T) {
	data, err := os.ReadFile("testdata/waystone/signing.txt")
	check(t, err)
	want := func(label string, b []byte) {
		t.Helper()
		if !strings.Contains("\n"+string(data), "\n"+label+" "+hex.EncodeToString(b)+"\n") {
			t.Fatalf("%s mismatch", label)
		}
	}

	var seed [64]byte
	for i := range seed {
		seed[i] = byte(i)
	}
	root, err := bip32.NewMaster(seed[:])
	check(t, err)
	hard, err := root.Derive(bip32.HardenedKeyStart + 7)
	check(t, err)
	child, err := hard.Derive(42)
	check(t, err)
	for name, node := range map[string]*bip32.ExtendedKey{
		"master": root, "hardened": hard, "normal": child,
	} {
		key, err := node.ECPrivKey()
		check(t, err)
		want(name, append(key.Serialize(), node.ChainCode()...))
	}

	parent, err := hard.Neuter()
	check(t, err)
	if _, err := parent.Derive(bip32.HardenedKeyStart); err == nil {
		t.Fatal("hardened public derivation")
	}
	if _, err := parent.ECPrivKey(); err == nil {
		t.Fatal("neutered node exposed secret")
	}

	pub, err := parent.Derive(42)
	check(t, err)
	p, err := pub.ECPubKey()
	check(t, err)
	want("normalPub", p.SerializePacked())
	if !bytes.Equal(pub.ChainCode(), child.ChainCode()) {
		t.Fatal("chain code mismatch")
	}

	key := signer(t, 3)
	msg := []byte("libp521")
	sig, err := schnorr.Sign(key, msg, schnorr.CustomNonce([32]byte{31: 4}))
	check(t, err)
	want("public", schnorr.SerializePubKey(key.PubKey()))
	want("signature", sig.Serialize())
	alt, err := schnorr.Sign(key, msg, schnorr.CustomNonce([32]byte{31: 4}),
		schnorr.WithCSHAKE128())
	check(t, err)
	want("alternative.signature", alt.Serialize())
	if alt.IsEqual(sig) || !alt.Verify(msg, key.PubKey()) {
		t.Fatal("alternative signer must use a different nonce and the same verifier")
	}
	parsed, err := schnorr.ParseSignature(sig.Serialize())
	check(t, err)
	if !parsed.IsEqual(sig) || !parsed.Verify(msg, key.PubKey()) || parsed.Verify(nil, key.PubKey()) {
		t.Fatal("unexpected signature verification")
	}
}

func TestInvalidKeys(t *testing.T) {
	for _, b := range [][]byte{nil, make([]byte, 66), bytes.Repeat([]byte{255}, 66)} {
		if k, p := p521.PrivKeyFromBytes(b); k != nil || p != nil {
			t.Fatal("invalid scalar accepted")
		}
	}
	if _, err := p521.NewPrivateKey(bytes.NewReader(nil)); err == nil {
		t.Fatal("short read")
	}
	if _, err := p521.ParsePubKey(make([]byte, 67)); err == nil {
		t.Fatal("invalid prefix")
	}

	var c musig2.Context
	if _, err := c.CombinedKey(); err == nil {
		t.Fatal("empty roster accepted")
	}
}

func nonce(v byte) musig2.SessionOption {
	b := [32]byte{31: v}
	return musig2.WithNonceReader(bytes.NewReader(b[:]))
}

func TestThreeSigners(t *testing.T) {
	keys := []*p521.PrivateKey{signer(t, 3), signer(t, 5), signer(t, 7)}
	pubs := []*p521.PublicKey{keys[0].PubKey(), keys[1].PubKey(), keys[2].PubKey()}
	var sessions []*musig2.Session
	var aggregate *p521.PublicKey
	msg := [32]byte{1}
	bound := musig2.WithMessage(msg)
	for i, k := range keys {
		ctx, err := musig2.NewContext(k, false, musig2.WithKnownSigners(pubs))
		check(t, err)
		aggregate, err = ctx.CombinedKey()
		check(t, err)
		if _, err := ctx.NewSession(nonce(1)); err != nil {
			t.Fatalf("preprocess without a message: %v", err)
		}
		if _, err := ctx.NewSession(bound); err == nil {
			t.Fatal("missing reader")
		}

		s, err := ctx.NewSession(bound, nonce(byte(i+6)))
		check(t, err)
		sessions = append(sessions, s)
	}

	// Each participant skips a different slot in the same roster.
	var shares []*musig2.PartialSignature
	for i, s := range sessions {
		if _, err := s.RegisterPubNonce(s.PublicNonce()); err == nil {
			t.Fatal("duplicate nonce")
		}
		for j, peer := range sessions {
			if i == j {
				continue
			}

			// A reserved bit in either commitment must leave the
			// same slot available for the peer's valid pair.
			for _, offset := range []int{0, p521.PubKeyBytesLenPacked} {
				bad := peer.PublicNonce()
				bad[offset] |= 0x20
				before := s.NumRegisteredNonces()
				done, err := s.RegisterPubNonce(bad)
				if err == nil || done || s.NumRegisteredNonces() != before {
					t.Fatalf("bad nonce at byte %d changed registration", offset)
				}
			}

			done, err := s.RegisterPubNonce(peer.PublicNonce())
			check(t, err)
			if done != (s.NumRegisteredNonces() == 3) {
				t.Fatal("registration state")
			}

			// The first retry is a duplicate. Once all peers
			// have registered, the full roster check runs first.
			before := s.NumRegisteredNonces()
			retry, err := s.RegisterPubNonce(peer.PublicNonce())
			if err == nil || retry || s.NumRegisteredNonces() != before {
				t.Fatal("repeated nonce changed registration")
			}
		}

		alias := *s
		share, err := s.Sign(msg)
		check(t, err)
		if _, err := alias.Sign(msg); err == nil {
			t.Fatal("nonce reuse")
		}

		var b bytes.Buffer
		check(t, share.Encode(&b))
		var decoded musig2.PartialSignature
		check(t, decoded.Decode(&b))
		shares = append(shares, &decoded)
	}

	for i, s := range sessions {
		for j, share := range shares {
			if i == j {
				continue
			}

			done, err := s.CombineSig(share)
			check(t, err)
			if done != (s.FinalSig() != nil) {
				t.Fatal("combination state")
			}
		}

		if !s.FinalSig().Verify(msg[:], aggregate) {
			t.Fatal("aggregate signature")
		}
	}

	ctx, err := musig2.NewContext(keys[0], false, musig2.WithKnownSigners(pubs))
	check(t, err)
	s, err := ctx.NewSession(bound, nonce(42))
	check(t, err)
	for _, peer := range sessions[1:] {
		_, err := s.RegisterPubNonce(peer.PublicNonce())
		check(t, err)
	}

	alias := *s
	if _, err := s.Sign([32]byte{}); err == nil {
		t.Fatal("wrong message")
	}
	if _, err := alias.Sign(msg); err == nil {
		t.Fatal("reuse after failure")
	}
}

// TestSessionVectors checks the public session transcript against the
// independent Lean oracle, including both partial signatures.
func TestSessionVectors(t *testing.T) {
	t.Run("bound", func(t *testing.T) {
		checkSessionVector(t, "session", 8, 9, musig2.WithMessage([32]byte{31: 1}))
	})
	t.Run("tweaked", func(t *testing.T) {
		checkSessionVector(t, "tweaked", 12, 13)
	})
	t.Run("preprocessed", func(t *testing.T) {
		checkSessionVector(t, "preprocess", 10, 11)
	})
}

func checkSessionVector(t *testing.T, name string, first, second byte,
	opts ...musig2.SessionOption) {

	data, err := os.ReadFile("testdata/waystone/" + name + ".txt")
	check(t, err)
	var got bytes.Buffer
	record := func(name string, b []byte) {
		got.WriteString(name + " " + hex.EncodeToString(b) + "\n")
	}

	a, b := signer(t, 3), signer(t, 5)
	roster := musig2.WithKnownSigners([]*p521.PublicKey{a.PubKey(), b.PubKey()})
	// Alice can publish her pair before either context exists. Bob
	// already knows the final key and message when he generates his.
	contextOpts := []musig2.ContextOption{roster}
	optsA := append([]musig2.SessionOption{nonce(first)}, opts...)
	optsB := append([]musig2.SessionOption{nonce(second)}, opts...)
	if name == "tweaked" {
		seed := [32]byte{31: first}
		pair, err := musig2.GenNonces(a, bytes.NewReader(seed[:]))
		check(t, err)
		optsA = []musig2.SessionOption{musig2.WithPreGeneratedNonce(pair)}
		optsB = append(optsB, musig2.WithMessage([32]byte{31: 1}))
		contextOpts = append(contextOpts, musig2.WithTweaks(
			[66]byte{65: 7}, [66]byte{65: 11},
		))
	}

	alice, err := musig2.NewContext(a, false, contextOpts...)
	check(t, err)
	bob, err := musig2.NewContext(b, false, contextOpts...)
	check(t, err)
	key, err := alice.CombinedKey()
	check(t, err)
	record("aggregate", schnorr.SerializePubKey(key))

	sa, err := alice.NewSession(optsA...)
	check(t, err)
	sb, err := bob.NewSession(optsB...)
	check(t, err)
	ra, rb := sa.PublicNonce(), sb.PublicNonce()
	record("nonceA", ra[:])
	record("nonceB", rb[:])

	_, err = sa.RegisterPubNonce(rb)
	check(t, err)
	_, err = sb.RegisterPubNonce(ra)
	check(t, err)
	msg := [32]byte{31: 1}
	za, err := sa.Sign(msg)
	check(t, err)
	zb, err := sb.Sign(msg)
	check(t, err)

	var share bytes.Buffer
	check(t, za.Encode(&share))
	record("shareA", share.Bytes())
	share.Reset()
	check(t, zb.Encode(&share))
	record("shareB", share.Bytes())

	_, err = sa.CombineSig(zb)
	check(t, err)
	_, err = sb.CombineSig(za)
	check(t, err)
	if !sa.FinalSig().Verify(msg[:], key) ||
		!bytes.Equal(sa.FinalSig().Serialize(), sb.FinalSig().Serialize()) {

		t.Fatal("signers disagree on the final signature")
	}
	record("combined", sa.FinalSig().Serialize())
	if !bytes.Equal(data, got.Bytes()) {
		t.Fatal("session differs from Lean transcript")
	}
}

// TestPreprocessedSession exchanges a nonce before the next commitment
// digest is available. The peer already knows the digest at NonceGen.
func TestPreprocessedSession(t *testing.T) {
	a, b := signer(t, 3), signer(t, 5)
	roster := musig2.WithKnownSigners([]*p521.PublicKey{a.PubKey(), b.PubKey()})
	alice, err := musig2.NewContext(a, false, roster)
	check(t, err)
	bob, err := musig2.NewContext(b, false, roster)
	check(t, err)
	key, err := alice.CombinedKey()
	check(t, err)

	if _, err := alice.NewSession(); err == nil {
		t.Fatal("preprocessing without randomness")
	}
	if _, err := alice.NewSession(musig2.WithNonceReader(
		bytes.NewReader(make([]byte, 31)),
	)); err == nil {
		t.Fatal("short nonce reader")
	}

	early, err := alice.NewSession(nonce(12))
	check(t, err)
	published := early.PublicNonce()
	alias := *early

	// A known all-zero digest must still select the bound transcript.
	// Repeat a test fixture solely to isolate the domain separation.
	var msg [32]byte
	fixed, err := alice.NewSession(nonce(12), musig2.WithMessage(msg))
	check(t, err)
	if fixed.PublicNonce() == published {
		t.Fatal("absent message confused with an all-zero digest")
	}

	peer, err := bob.NewSession(nonce(13), musig2.WithMessage(msg))
	check(t, err)
	_, err = peer.RegisterPubNonce(published)
	check(t, err)
	_, err = early.RegisterPubNonce(peer.PublicNonce())
	check(t, err)
	x, err := early.Sign(msg)
	check(t, err)
	if _, err := alias.Sign([32]byte{1}); err == nil {
		t.Fatal("signed another digest through a session copy")
	}
	y, err := peer.Sign(msg)
	check(t, err)
	_, err = early.CombineSig(y)
	check(t, err)
	_, err = peer.CombineSig(x)
	check(t, err)
	if !early.FinalSig().IsEqual(peer.FinalSig()) ||
		!early.FinalSig().Verify(msg[:], key) {

		t.Fatal("mixed session signature")
	}

	incomplete, err := alice.NewSession(nonce(14))
	check(t, err)
	copySession := *incomplete
	if _, err := incomplete.Sign(msg); err == nil {
		t.Fatal("signed without peer nonce")
	}

	// Late registration fills the last slot, but the first attempt
	// consumed the callback shared by both handles.
	full, err := copySession.RegisterPubNonce(peer.PublicNonce())
	check(t, err)
	if !full || incomplete.NumRegisteredNonces() != 2 {
		t.Fatal("late registration did not complete the shared roster")
	}
	if sig, err := copySession.Sign(msg); err == nil || sig != nil {
		t.Fatal("reused nonce after incomplete signing attempt")
	}
	if done, err := incomplete.CombineSig(y); err == nil || done {
		t.Fatal("accepted a peer share without a local share")
	}
	if incomplete.FinalSig() != nil || copySession.FinalSig() != nil {
		t.Fatal("cached a signature after incomplete signing")
	}
}

// TestPackedPoints checks both lifts, including the all-zero HD encoding.
// The same point has a nonzero header when serialized for Schnorr.
func TestPackedPoints(t *testing.T) {
	for _, key := range []*p521.PublicKey{nil, {}} {
		if key.SerializePacked() != nil {
			t.Fatal("invalid key serialized as a point")
		}
		if _, err := musig2.NewContext(signer(t, 3), false, musig2.WithKnownSigners(
			[]*p521.PublicKey{signer(t, 3).PubKey(), key},
		)); err == nil {
			t.Fatal("invalid roster key")
		}
	}

	zero, err := p521.ParsePacked(make([]byte, 66))
	check(t, err)
	for _, pub := range []*p521.PublicKey{zero, signer(t, 1).PubKey(), signer(t, 3).PubKey()} {
		sec := pub.SerializeCompressed()
		buf := pub.SerializePacked()
		if len(buf) != 66 || buf[0] != sec[1]|(sec[0]&1)<<7 || !bytes.Equal(buf[1:], sec[2:]) {
			t.Fatal("packed point differs from SEC")
		}
		decoded, err := schnorr.ParsePubKey(schnorr.SerializePubKey(pub))
		check(t, err)
		if !decoded.IsEqual(pub) {
			t.Fatal("point did not round trip")
		}

		buf[0] ^= 0x80
		neg, err := p521.ParsePacked(buf)
		check(t, err)
		sec[0] ^= 1
		if pub.IsEqual(neg) || !bytes.Equal(neg.SerializeCompressed(), sec) {
			t.Fatal("flipping parity did not negate the point")
		}

		for bit := byte(2); bit < 128; bit <<= 1 {
			bad := bytes.Clone(buf)
			bad[0] |= bit
			if _, err := p521.ParsePacked(bad); err == nil {
				t.Fatalf("accepted reserved bit %x", bit)
			}
		}
	}
	prime := bytes.Repeat([]byte{255}, 66)
	prime[0] = 1
	for _, bad := range [][]byte{nil, make([]byte, 65), signer(t, 1).PubKey().SerializeCompressed(), prime} {
		if _, err := p521.ParsePacked(bad); err == nil {
			t.Fatal("accepted invalid packed key")
		}
	}
}

// TestParityBinding flips the key and nonce independently. Each altered
// point is valid, but the original equation must no longer verify.
func TestParityBinding(t *testing.T) {
	msg := []byte("packed")
	for _, v := range []byte{1, 3} {
		key := signer(t, v)
		pub := key.PubKey()
		sig, err := schnorr.Sign(key, msg)
		check(t, err)
		encoded := pub.SerializePacked()
		encoded[0] ^= 0x80
		neg, err := p521.ParsePacked(encoded)
		check(t, err)
		raw := sig.Serialize()
		raw[0] ^= 2
		flipped, err := schnorr.ParseSignature(raw)
		check(t, err)
		good := schnorr.BatchItem{PubKey: pub, Signature: sig, Message: msg}
		for _, bad := range []schnorr.BatchItem{
			{PubKey: neg, Signature: sig, Message: msg},
			{PubKey: pub, Signature: flipped, Message: msg},
		} {
			if bad.Signature.Verify(msg, bad.PubKey) {
				t.Fatal("accepted flipped parity")
			}
			draw := [66]byte{65: 1}
			ok, err := schnorr.BatchVerify([]schnorr.BatchItem{good, bad}, bytes.NewReader(draw[:]))
			check(t, err)
			if ok {
				t.Fatal("batch accepted flipped parity")
			}
		}
	}
}

// compactEarlier changes only the wire encoding. The old transcript
// must still fail verification after a successful parse.
func compactEarlier(t *testing.T, sig []byte) []byte {
	t.Helper()
	if len(sig) != 132 {
		t.Fatal("unexpected earlier signature length")
	}
	if _, err := schnorr.ParseSignature(sig); err == nil {
		t.Fatal("accepted expanded signature")
	}
	wire := append([]byte(nil), sig[:66]...)
	wire[0] = 0x18 | (wire[0] & 1) | (wire[0]>>7)<<1 | sig[66]<<2
	return append(wire, sig[67:]...)
}

// TestLegacyTranscript checks domain separation where the point bytes
// themselves cannot identify a profile.
func TestLegacyTranscript(t *testing.T) {
	data, err := os.ReadFile("testdata/shake256.txt")
	check(t, err)
	records := make(map[string][]byte)
	for line := range strings.Lines(string(data)) {
		name, value, _ := strings.Cut(strings.TrimSpace(line), " ")
		records[name], err = hex.DecodeString(value)
		check(t, err)
	}
	pk, err := p521.ParsePacked(records["public"])
	check(t, err)
	sig, err := schnorr.ParseSignature(compactEarlier(t, records["signature"]))
	check(t, err)
	if sig.Verify([]byte("libp521"), pk) {
		t.Fatal("accepted v1 signature")
	}
}

// TestZeroNoncePair distinguishes a valid pair of x=0 points from slots
// that have not received a commitment yet.
func TestZeroNoncePair(t *testing.T) {
	keys := []*p521.PrivateKey{signer(t, 3), signer(t, 5), signer(t, 7)}
	pubs := []*p521.PublicKey{keys[0].PubKey(), keys[1].PubKey(), keys[2].PubKey()}
	for i, key := range keys {
		ctx, err := musig2.NewContext(key, false, musig2.WithKnownSigners(pubs))
		check(t, err)
		s, err := ctx.NewSession(nonce(byte(90 + i)))
		check(t, err)
		var pair [musig2.PubNonceSize]byte
		if _, err := s.RegisterPubNonce(pair); err == nil {
			t.Fatal("accepted an untyped all-zero nonce pair")
		}
		pair[0], pair[66] = 8, 8
		done, err := s.RegisterPubNonce(pair)
		check(t, err)
		if done || s.NumRegisteredNonces() != 2 {
			t.Fatal("unexpected registration count")
		}
		if _, err := s.RegisterPubNonce(pair); err == nil || s.NumRegisteredNonces() != 2 {
			t.Fatal("accepted duplicate zero pair")
		}
		if _, err := s.RegisterPubNonce(s.PublicNonce()); err == nil {
			t.Fatal("accepted duplicate local pair")
		}
		pair[0] = 0x0a
		done, err = s.RegisterPubNonce(pair)
		check(t, err)
		if !done {
			t.Fatal("missing final nonce pair")
		}
	}
}

// TestProfileSeparation checks the earlier signatures and aggregate keys.
// Only v6 and Waystone share the same wallet derivation.
// Use the original odd public point for Waystone and also check each earlier
// signature with the exact public bytes that accompanied it.
func TestProfileSeparation(t *testing.T) {
	for _, profile := range []struct {
		name  string
		path  string
		xOnly bool
	}{
		{"v1", "testdata/shake256.txt", true},
		{"v2", "testdata/draw66/shake256.txt", true},
		{"v3", "testdata/packed/shake256.txt", false},
		{"v4", "testdata/packed66/shake256.txt", false},
		{"v5", "testdata/short256/shake256.txt", false},
		{"v6", "testdata/masked521/shake256.txt", false},
	} {
		t.Run(profile.name, func(t *testing.T) {
			checkEarlierProfile(t, profile.path, profile.xOnly, profile.name == "v6")
		})
	}
}

func checkEarlierProfile(t *testing.T, path string, xOnly, sameWallet bool) {
	t.Helper()

	data, err := os.ReadFile(path)
	check(t, err)

	legacy := make(map[string][]byte)
	for _, line := range strings.Split(strings.TrimSpace(string(data)), "\n") {
		name, value, ok := strings.Cut(line, " ")
		if !ok {
			t.Fatal("malformed earlier vector")
		}
		legacy[name], err = hex.DecodeString(value)
		check(t, err)
	}

	key := signer(t, 3)
	pub := key.PubKey()
	encoded := pub.SerializePacked()
	if xOnly {
		// The two x-only profiles discard the parity of 3G.
		encoded[0] &= 1
	}
	if !bytes.Equal(encoded, legacy["public"]) {
		t.Fatal("unexpected public key encoding")
	}
	original, err := p521.ParsePacked(legacy["public"])
	check(t, err)
	sig, err := schnorr.ParseSignature(compactEarlier(t, legacy["signature"]))
	check(t, err)
	if sig.Verify([]byte("libp521"), original) || sig.Verify([]byte("libp521"), pub) {
		t.Fatal("earlier signature verified under Waystone")
	}

	var seed [64]byte
	for i := range seed {
		seed[i] = byte(i)
	}
	root, err := bip32.NewMaster(seed[:])
	check(t, err)
	priv, err := root.ECPrivKey()
	check(t, err)
	old := legacy["master"]
	if len(old) != 130 || bytes.Equal(priv.Serialize(), old[:66]) != sameWallet ||
		bytes.Equal(root.ChainCode(), old[66:]) != sameWallet {

		t.Fatal("unexpected root or chain code across profiles")
	}

	keys := []*p521.PublicKey{pub, signer(t, 5).PubKey()}
	ctx, err := musig2.NewContext(key, false, musig2.WithKnownSigners(keys))
	check(t, err)
	aggregate, err := ctx.CombinedKey()
	check(t, err)
	if len(legacy["aggregate"]) != 66 ||
		bytes.Equal(aggregate.SerializePacked(), legacy["aggregate"]) {

		t.Fatal("expected a distinct Waystone aggregate")
	}
}

// TestReservedNonces checks both one-use boundaries, at context attachment
// and when the signer is asked for a response.
func TestReservedNonces(t *testing.T) {
	a, b := signer(t, 3), signer(t, 5)
	reserve := func(v byte) *musig2.Nonces {
		t.Helper()
		seed := [32]byte{31: v}
		pair, err := musig2.GenNonces(a, bytes.NewReader(seed[:]))
		check(t, err)
		return pair
	}

	pair := reserve(1)
	public := pair.PublicNonce()
	alias := *pair
	roster := musig2.WithKnownSigners([]*p521.PublicKey{b.PubKey(), a.PubKey()})
	alice, err := musig2.NewContext(a, true, roster)
	check(t, err)
	bob, err := musig2.NewContext(b, true, roster)
	check(t, err)
	tweaked, err := musig2.NewContext(a, true, roster,
		musig2.WithTweaks([66]byte{65: 2}))
	check(t, err)

	if _, err := musig2.GenNonces(a, bytes.NewReader([]byte{1})); err == nil {
		t.Fatal("accepted short randomness")
	}
	for _, bad := range [][]musig2.SessionOption{
		{musig2.WithPreGeneratedNonce(nil)},
		{musig2.WithPreGeneratedNonce(&musig2.Nonces{})},
		{musig2.WithPreGeneratedNonce(reserve(2)), nonce(3)},
		{musig2.WithPreGeneratedNonce(reserve(4)), musig2.WithPreGeneratedNonce(reserve(5))},
	} {
		if _, err := alice.NewSession(bad...); err == nil {
			t.Fatal("accepted an invalid nonce source")
		}
	}

	wrong := musig2.WithPreGeneratedNonce(reserve(6))
	if _, err := bob.NewSession(wrong); err == nil {
		t.Fatal("accepted a pair for another key")
	}
	if _, err := alice.NewSession(wrong); err == nil {
		t.Fatal("reused a pair after a failed claim")
	}

	var msg [32]byte
	s, err := alice.NewSession(musig2.WithPreGeneratedNonce(pair), musig2.WithMessage(msg))
	check(t, err)
	if public != s.PublicNonce() {
		t.Fatal("reservation changed during attachment")
	}
	if _, err := tweaked.NewSession(musig2.WithPreGeneratedNonce(&alias)); err == nil {
		t.Fatal("attached a copy to another aggregate key")
	}

	peer, err := bob.NewSession(nonce(7))
	check(t, err)
	_, err = s.RegisterPubNonce(peer.PublicNonce())
	check(t, err)
	if _, err := s.Sign([32]byte{31: 1}); err == nil {
		t.Fatal("signed the wrong message")
	}
	if _, err := s.Sign(msg); err == nil {
		t.Fatal("retried after a message mismatch")
	}

	// A reservation can also bind the message when the context is ready.
	fixed, err := alice.NewSession(
		musig2.WithMessage(msg), musig2.WithPreGeneratedNonce(reserve(9)),
	)
	check(t, err)
	otherPeer, err := bob.NewSession(nonce(10))
	check(t, err)
	_, err = fixed.RegisterPubNonce(otherPeer.PublicNonce())
	check(t, err)
	_, err = otherPeer.RegisterPubNonce(fixed.PublicNonce())
	check(t, err)
	_, err = fixed.Sign(msg)
	check(t, err)
	share, err := otherPeer.Sign(msg)
	check(t, err)
	_, err = fixed.CombineSig(share)
	check(t, err)
	key, err := alice.CombinedKey()
	check(t, err)
	if !fixed.FinalSig().Verify(msg[:], key) {
		t.Fatal("reserved pair failed with an agreed message")
	}

	// Use the same test seed to isolate domain separation.
	regular, err := alice.NewSession(nonce(1))
	check(t, err)
	bound, err := alice.NewSession(nonce(1), musig2.WithMessage(msg))
	check(t, err)
	if public == regular.PublicNonce() || public == bound.PublicNonce() {
		t.Fatal("early nonce collided with a roster-bound pair")
	}

	// Competing contexts may share the handle, never the resulting session.
	shared := reserve(8)
	other := *shared
	result := make(chan error, 2)
	for _, handle := range []*musig2.Nonces{shared, &other} {
		go func(h *musig2.Nonces) {
			_, err := alice.NewSession(musig2.WithPreGeneratedNonce(h))
			result <- err
		}(handle)
	}
	if (<-result == nil) == (<-result == nil) {
		t.Fatal("expected exactly one successful nonce claim")
	}
}

// TestTweakAgreement checks repeated options, zero, and peer disagreement.
func TestTweakAgreement(t *testing.T) {
	a, b := signer(t, 3), signer(t, 5)
	roster := musig2.WithKnownSigners([]*p521.PublicKey{a.PubKey(), b.PubKey()})
	alice, err := musig2.NewContext(a, false, roster,
		musig2.WithTweaks([66]byte{65: 7}),
		musig2.WithTweaks([66]byte{}, [66]byte{65: 11}))
	check(t, err)
	single, err := musig2.NewContext(a, false, roster, musig2.WithTweaks([66]byte{65: 18}))
	check(t, err)
	q, err := alice.CombinedKey()
	check(t, err)
	want, err := single.CombinedKey()
	check(t, err)
	if !q.IsEqual(want) {
		t.Fatal("repeated tweaks disagree with their sum")
	}
	if _, err := musig2.NewContext(a, false, roster, musig2.WithTweaks([66]byte{0: 2})); err == nil {
		t.Fatal("accepted a noncanonical tweak")
	}

	bob, err := musig2.NewContext(b, false, roster)
	check(t, err)
	sa, err := alice.NewSession(nonce(21))
	check(t, err)
	sb, err := bob.NewSession(nonce(22))
	check(t, err)
	_, err = sa.RegisterPubNonce(sb.PublicNonce())
	check(t, err)
	_, err = sb.RegisterPubNonce(sa.PublicNonce())
	check(t, err)
	_, err = sa.Sign([32]byte{})
	check(t, err)
	z, err := sb.Sign([32]byte{})
	check(t, err)
	if _, err := sa.CombineSig(z); err == nil || sa.FinalSig() != nil {
		t.Fatal("combined shares for different aggregate keys")
	}
}
