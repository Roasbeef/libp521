package schnorr

import (
	"bytes"
	"crypto/sha256"
	"crypto/sha3"
	"encoding/hex"
	"testing"

	"github.com/roasbeef/libp521"
)

// TestTypedKeys covers both values of bit 520. The wallet and signer
// exchange the same key object but use different bytes at their boundaries.
func TestTypedKeys(t *testing.T) {
	for i := range 256 {
		typed := [66]byte{0: byte(i), 65: 3}
		key, err := ParsePrivateKey(typed[:])
		if i != 0x10 && i != 0x14 {
			if err == nil {
				t.Fatalf("accepted secret key header %02x", i)
			}
			continue
		}

		raw := [66]byte{0: byte((i - 16) / 4), 65: 3}
		if err != nil || !bytes.Equal(key.Serialize(), raw[:]) ||
			!bytes.Equal(SerializePrivateKey(key), typed[:]) {
			t.Fatalf("failed to round-trip header %02x", i)
		}
		if _, err := p521.ParsePrivateKey(typed[:]); err == nil {
			t.Fatal("wallet accepted a typed key as a raw scalar")
		}
		if _, err := ParsePubKey(typed[:]); err == nil {
			t.Fatal("signer accepted a private key as a point")
		}
		sig, err := Sign(key, nil)
		if err != nil || !sig.Verify(nil, key.PubKey()) {
			t.Fatal("signing with the decoded scalar failed")
		}
	}

	n, err := hex.DecodeString("14fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409")
	if err != nil || len(n) != 66 {
		t.Fatal("invalid order fixture")
	}
	zero := [66]byte{0x10}
	for _, bad := range [][]byte{nil, n[:65], n, append(bytes.Clone(n), 0), zero[:]} {
		if _, err := ParsePrivateKey(bad); err == nil {
			t.Fatal("accepted invalid private key")
		}
	}
	n[65]--
	if _, err := ParsePrivateKey(n); err != nil {
		t.Fatal("rejected n-1")
	}
	if SerializePrivateKey(nil) != nil || SerializePrivateKey(&p521.PrivateKey{}) != nil {
		t.Fatal("serialized an invalid private key")
	}
}

// TestZeroX checks both lifts of x = 0. The header distinguishes each
// finite point from an empty buffer and from a scalar with the same tail.
func TestZeroX(t *testing.T) {
	for i := range 256 {
		buf := [66]byte{byte(i)}
		p, err := ParsePubKey(buf[:])
		if i == 9 || i == 11 {
			// These headers encode x = 2^520.
			continue
		}
		if i != 8 && i != 10 {
			if err == nil {
				t.Fatalf("accepted point header %02x", i)
			}
			continue
		}
		sec := [67]byte{byte(2 + (i-8)/2)}
		if err != nil || !bytes.Equal(p.SerializeCompressed(), sec[:]) ||
			!bytes.Equal(SerializePubKey(p), buf[:]) {
			t.Fatalf("failed to decode point with header %02x", i)
		}
	}
}

// TestDeterministicWeights builds the input column by column. The two
// trailing coefficients are consecutive 16-byte chunks of one stream.
func TestDeterministicWeights(t *testing.T) {
	a := signedItem(t, 3, []byte("a"))
	b := signedItem(t, 5, []byte("longer message"))
	c := signedItem(t, 7, nil)
	items := []BatchItem{a, b, c}
	input := bytes.Join([][]byte{
		SerializePubKey(a.PubKey), SerializePubKey(b.PubKey), SerializePubKey(c.PubKey),
		a.Message, b.Message, c.Message,
		a.Signature.Serialize(), b.Signature.Serialize(), c.Signature.Serialize(),
	}, nil)
	seed := sha256.Sum256(input)
	stream := sha3.SumSHAKE256(seed[:], 32)
	want := [3][66]byte{{65: 1}}
	copy(want[1][50:], stream[:16])
	copy(want[2][50:], stream[16:])
	got := deterministicWeights(items)
	if len(got) != len(want) || [3][66]byte(got) != want {
		t.Fatal("unexpected batch seed or coefficient order")
	}
	checkBatch(t, items, nil, true)
}
