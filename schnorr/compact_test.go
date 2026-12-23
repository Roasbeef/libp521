package schnorr

import (
	"bytes"
	"encoding/hex"
	"testing"
)

// TestCompactSignature covers all eight combinations of the three data
// bits. Each x comes from a real point, so either parity is valid.
func TestCompactSignature(t *testing.T) {
	var seen [2]bool
	for i := byte(1); i < 32; i++ {
		_, pub := adaptorKeys(t, i)
		r := SerializePubKey(pub)
		x := r[0] & 1
		if seen[x] {
			continue
		}
		seen[x] = true
		for _, parity := range []byte{0, 2} {
			for _, high := range []byte{0, 1} {
				var sig Signature
				copy(sig.data[:66], r)
				sig.data[0] = 8 | parity | x
				sig.data[66] = high
				sig.data[67] = 0x42
				sig.data[131] = 0xa5

				wire := sig.Serialize()
				if len(wire) != 131 || wire[0] != 0x18|parity|high<<2|x ||
					!bytes.Equal(wire[1:66], sig.data[1:66]) || !bytes.Equal(wire[66:], sig.data[67:]) {
					t.Fatal("unexpected signature layout")
				}

				got, err := ParseSignature(wire)
				if err != nil || !sig.IsEqual(got) || !bytes.Equal(got.Serialize(), wire) {
					t.Fatalf("failed to round-trip %02x: %v", wire[0], err)
				}
				for _, bit := range []byte{8, 16, 32, 64, 128} {
					wire[0] ^= bit
					if _, err := ParseSignature(wire); err == nil {
						t.Fatalf("accepted reserved bit %02x", bit)
					}
					wire[0] ^= bit
				}
			}
		}
	}
	if !seen[0] || !seen[1] {
		t.Fatal("missing coordinate high bit")
	}
}

// TestCompactBounds checks that neither half of the signature is reduced
// during decoding. The largest valid response is n-1.
func TestCompactBounds(t *testing.T) {
	_, pub := adaptorKeys(t, 3)
	var full Signature
	copy(full.data[:66], SerializePubKey(pub))
	n, err := hex.DecodeString("01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409")
	if err != nil || len(n) != 66 {
		t.Fatal("bad order fixture")
	}
	copy(full.data[66:], n)
	if _, err := ParseSignature(full.Serialize()); err == nil {
		t.Fatal("accepted s = n")
	}
	full.data[131]--
	if _, err := ParseSignature(full.Serialize()); err != nil {
		t.Fatalf("rejected s = n-1: %v", err)
	}
	for _, bad := range [][]byte{nil, full.Serialize()[:130], full.data[:], append(full.Serialize(), 0)} {
		if _, err := ParseSignature(bad); err == nil {
			t.Fatalf("accepted length %d", len(bad))
		}
	}
	full.data[0] = 9
	for i := 1; i < 66; i++ {
		full.data[i] = 255
	}
	if _, err := ParseSignature(full.Serialize()); err == nil {
		t.Fatal("accepted x = p")
	}
}
