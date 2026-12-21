package p521

import (
	"bytes"
	"crypto/ecdh"
	"crypto/rand"
	"testing"
)

// stdKey returns the crypto/ecdh form of a private key.
func stdKey(t *testing.T, k *PrivateKey) *ecdh.PrivateKey {
	t.Helper()

	std, err := ecdh.P521().NewPrivateKey(k.Serialize())
	if err != nil {
		t.Fatal(err)
	}

	return std
}

// TestECDHMatchesStdlib compares the x coordinate with crypto/ecdh and checks
// that both parties compute the same full point.
func TestECDHMatchesStdlib(t *testing.T) {
	var parity [2]bool
	for range 64 {
		a, err := NewPrivateKey(rand.Reader)
		if err != nil {
			t.Fatal(err)
		}
		b, err := NewPrivateKey(rand.Reader)
		if err != nil {
			t.Fatal(err)
		}

		s1, err := a.ECDH(b.PubKey())
		if err != nil {
			t.Fatal(err)
		}
		s2, err := b.ECDH(a.PubKey())
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(s1, s2) {
			t.Fatal("the two sides disagree")
		}

		want, err := stdKey(t, a).ECDH(stdKey(t, b).PublicKey())
		if err != nil {
			t.Fatal(err)
		}
		parity[s1[0]>>7] = true
		x := bytes.Clone(s1)
		x[0] &= 0x7f
		if !bytes.Equal(x, want) {
			t.Fatal("x differs from crypto/ecdh")
		}

		// The result is itself a packed point.
		if _, err := ParsePacked(s1); err != nil {
			t.Fatal(err)
		}
	}
	if !parity[0] || !parity[1] {
		t.Fatal("only one parity seen")
	}
}

// TestECDHNegatedKey checks that negating the public key flips the parity bit
// of the secret and nothing else.
func TestECDHNegatedKey(t *testing.T) {
	k, pub := PrivKeyFromBytes(append(make([]byte, 65), 7))
	packed := pub.SerializePacked()
	s1, err := k.ECDH(pub)
	if err != nil {
		t.Fatal(err)
	}

	packed[0] ^= 0x80
	neg, err := ParsePacked(packed)
	if err != nil {
		t.Fatal(err)
	}
	s2, err := k.ECDH(neg)
	if err != nil {
		t.Fatal(err)
	}

	s2[0] ^= 0x80
	if !bytes.Equal(s1, s2) {
		t.Fatal("expected only the parity to change")
	}
}

// TestECDHRejectsInvalidKeys checks nil keys and the invalid zero values.
func TestECDHRejectsInvalidKeys(t *testing.T) {
	k, pub := PrivKeyFromBytes(append(make([]byte, 65), 1))
	for _, c := range []struct {
		k *PrivateKey
		p *PublicKey
	}{
		{nil, pub}, {k, nil}, {&PrivateKey{}, pub}, {k, &PublicKey{}},
	} {
		if s, err := c.k.ECDH(c.p); err == nil || s != nil {
			t.Fatal("accepted an invalid key")
		}
	}
}

func BenchmarkECDH(b *testing.B) {
	k, pub := PrivKeyFromBytes(bytes.Repeat([]byte{1}, 66))
	if k == nil {
		b.Fatal("invalid benchmark key")
	}
	for b.Loop() {
		if _, err := k.ECDH(pub); err != nil {
			b.Fatal(err)
		}
	}
}
