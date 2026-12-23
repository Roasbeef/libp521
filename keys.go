// Package p521 provides keys for the experimental libp521 protocols.
// The wire formats are specific to these drafts.
package p521

import (
	"errors"
	"io"

	"github.com/roasbeef/libp521/internal/curve"
)

const (
	PrivKeyBytesLen          = 66
	PubKeyBytesLenCompressed = 67
	PubKeyBytesLenPacked     = 66
)

// PrivateKey holds a canonical nonzero scalar. The zero value is invalid.
type PrivateKey struct {
	key [PrivKeyBytesLen]byte
}

// PublicKey stores a full point in SEC compressed form.
type PublicKey struct {
	key [PubKeyBytesLenCompressed]byte
}

// ParsePrivateKey rejects zero and out-of-range scalars without reducing them.
func ParsePrivateKey(b []byte) (*PrivateKey, error) {
	if len(b) != PrivKeyBytesLen {
		return nil, errors.New("invalid private key length")
	}

	k := [PrivKeyBytesLen]byte(b)
	if k == ([PrivKeyBytesLen]byte{}) || !curve.ValidScalar(k) {
		return nil, errors.New("invalid private scalar")
	}

	return &PrivateKey{key: k}, nil
}

// NewPrivateKey reads from a caller-supplied cryptographic random source.
// Clear the seven unused bits to draw uniformly from the 521-bit interval.
// An invalid draw returns an error so a broken reader cannot loop forever.
func NewPrivateKey(r io.Reader) (*PrivateKey, error) {
	if r == nil {
		return nil, errors.New("missing randomness source")
	}

	var buf [PrivKeyBytesLen]byte
	if _, err := io.ReadFull(r, buf[:]); err != nil {
		return nil, err
	}

	buf[0] &= 1
	return ParsePrivateKey(buf[:])
}

// PrivKeyFromBytes returns a key pair or two nil pointers for invalid input.
func PrivKeyFromBytes(b []byte) (*PrivateKey, *PublicKey) {
	k, err := ParsePrivateKey(b)
	if err != nil {
		return nil, nil
	}

	return k, k.PubKey()
}

// PubKey derives the public point, returning nil for an invalid private key.
func (k *PrivateKey) PubKey() *PublicKey {
	if k == nil {
		return nil
	}

	p, ok := curve.PublicKey(k.key)
	if !ok {
		return nil
	}

	return &PublicKey{key: p}
}

// Serialize returns an independent copy of the private scalar.
func (k PrivateKey) Serialize() []byte {
	return k.key[:]
}

// ParsePubKey decodes a compressed, finite P-521 point.
func ParsePubKey(b []byte) (*PublicKey, error) {
	if len(b) != PubKeyBytesLenCompressed {
		return nil, errors.New("invalid compressed key length")
	}

	p := [PubKeyBytesLenCompressed]byte(b)
	if !curve.ValidPoint(p) {
		return nil, errors.New("invalid compressed point")
	}

	return &PublicKey{key: p}, nil
}

// SerializeCompressed returns an independent copy of the compressed point.
func (k PublicKey) SerializeCompressed() []byte {
	return k.key[:]
}

// ParsePacked decodes a full point with y parity in the high bit of x.
// The remaining six spare bits must be zero.
func ParsePacked(b []byte) (*PublicKey, error) {
	if len(b) != PubKeyBytesLenPacked {
		return nil, errors.New("invalid packed key length")
	}
	sec := curve.Unpack([PubKeyBytesLenPacked]byte(b))
	return ParsePubKey(sec[:])
}

// SerializePacked returns the HD and ECDH encoding, or nil for an invalid key.
// Schnorr signing uses schnorr.SerializePubKey instead.
// The all-zero encoding is a finite point, so it cannot signal an error.
func (k *PublicKey) SerializePacked() []byte {
	if k == nil || k.key[0] == 0 {
		return nil
	}
	buf := curve.Pack(k.key)
	return buf[:]
}

// IsEqual compares both the x coordinate and the parity.
func (k *PublicKey) IsEqual(other *PublicKey) bool {
	return k != nil && other != nil && k.key == other.key
}
