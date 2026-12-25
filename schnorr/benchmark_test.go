package schnorr_test

import (
	"bytes"
	"crypto/sha256"
	"testing"

	p521 "github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/schnorr"
)

// BenchmarkPublic measures each API operation with the key and message prepared.
func BenchmarkPublic(b *testing.B) {
	key, pub := p521.PrivKeyFromBytes(bytes.Repeat([]byte{1}, 66))
	msg := sha256.Sum256([]byte("libp521 challenge multiplication"))
	sig, err := schnorr.Sign(key, msg[:])
	if err != nil || !sig.Verify(msg[:], pub) || sig.Verify(msg[1:], pub) {
		b.Fatal("bad control signature")
	}
	b.Run("Verify", func(b *testing.B) {
		for b.Loop() {
			if !sig.Verify(msg[:], pub) {
				b.Fatal("verification failed")
			}
		}
	})
	b.Run("Sign", func(b *testing.B) {
		for b.Loop() {
			if _, err := schnorr.Sign(key, msg[:]); err != nil {
				b.Fatal(err)
			}
		}
	})
}
