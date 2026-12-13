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
	data, err := os.ReadFile("testdata/shake256.txt")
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
	want("normalPub", p.SerializeCompressed())
	if !bytes.Equal(pub.ChainCode(), child.ChainCode()) {
		t.Fatal("chain code mismatch")
	}

	key := signer(t, 3)
	msg := []byte("libp521")
	sig, err := schnorr.Sign(key, msg, schnorr.CustomNonce([32]byte{31: 4}))
	check(t, err)
	want("public", schnorr.SerializePubKey(key.PubKey()))
	want("signature", sig.Serialize())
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

			// A bad prefix in either commitment must leave the
			// same slot available for the peer's valid pair.
			for _, offset := range []int{0, p521.PubKeyBytesLenCompressed} {
				bad := peer.PublicNonce()
				bad[offset] = 4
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
	t.Run("preprocessed", func(t *testing.T) {
		checkSessionVector(t, "preprocess", 10, 11)
	})
}

func checkSessionVector(t *testing.T, name string, first, second byte,
	opts ...musig2.SessionOption) {

	data, err := os.ReadFile("testdata/" + name + ".txt")
	check(t, err)
	var got bytes.Buffer
	record := func(name string, b []byte) {
		got.WriteString(name + " " + hex.EncodeToString(b) + "\n")
	}

	a, b := signer(t, 3), signer(t, 5)
	roster := musig2.WithKnownSigners([]*p521.PublicKey{a.PubKey(), b.PubKey()})
	alice, err := musig2.NewContext(a, false, roster)
	check(t, err)
	bob, err := musig2.NewContext(b, false, roster)
	check(t, err)
	key, err := alice.CombinedKey()
	check(t, err)
	record("aggregate", schnorr.SerializePubKey(key))

	sa, err := alice.NewSession(append(opts, nonce(first))...)
	check(t, err)
	sb, err := bob.NewSession(append(opts, nonce(second))...)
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

// TestProfileSeparation uses the frozen v1 records to check that changing
// the profile changes both signature challenges and wallet derivation.
// Explicit private keys retain the same public point across versions.
func TestProfileSeparation(t *testing.T) {
	data, err := os.ReadFile("testdata/v1/shake256.txt")
	check(t, err)

	legacy := make(map[string][]byte)
	for _, line := range strings.Split(strings.TrimSpace(string(data)), "\n") {
		name, value, ok := strings.Cut(line, " ")
		if !ok {
			t.Fatal("malformed v1 vector")
		}
		legacy[name], err = hex.DecodeString(value)
		check(t, err)
	}

	key := signer(t, 3)
	pub := key.PubKey()
	if !bytes.Equal(schnorr.SerializePubKey(pub), legacy["public"]) {
		t.Fatal("public point changed")
	}
	sig, err := schnorr.ParseSignature(legacy["signature"])
	check(t, err)
	if sig.Verify([]byte("libp521"), pub) {
		t.Fatal("v1 signature verified under v2")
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
	if len(old) != 130 || bytes.Equal(priv.Serialize(), old[:66]) ||
		bytes.Equal(root.ChainCode(), old[66:]) {

		t.Fatal("expected a distinct v2 root and chain code")
	}

	keys := []*p521.PublicKey{pub, signer(t, 5).PubKey()}
	ctx, err := musig2.NewContext(key, false, musig2.WithKnownSigners(keys))
	check(t, err)
	aggregate, err := ctx.CombinedKey()
	check(t, err)
	if len(legacy["aggregate"]) != 66 ||
		bytes.Equal(schnorr.SerializePubKey(aggregate), legacy["aggregate"]) {

		t.Fatal("expected a distinct v2 aggregate")
	}
}
