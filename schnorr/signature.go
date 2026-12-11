// Package schnorr implements the experimental x-only P-521 signature draft.
package schnorr

import (
	"errors"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/internal/curve"
)

const (
	PubKeyBytesLen = 66
	SignatureSize  = 132
)

// ParsePubKey lifts the x coordinate to the point with even y.
func ParsePubKey(b []byte) (*p521.PublicKey, error) {
	if len(b) != PubKeyBytesLen {
		return nil, errors.New("invalid x-only key length")
	}

	return p521.ParsePubKey(append([]byte{2}, b...))
}

// SerializePubKey discards parity only at the x-only boundary.
func SerializePubKey(p *p521.PublicKey) []byte {
	if p == nil {
		return nil
	}

	key := p.SerializeCompressed()
	if key[0] == 0 {
		return nil
	}

	return key[1:]
}

// Signature encodes the nonce x coordinate followed by the response scalar.
type Signature struct {
	data [SignatureSize]byte
}

// ParseSignature enforces the field and scalar bounds independently.
func ParseSignature(b []byte) (*Signature, error) {
	if len(b) != SignatureSize {
		return nil, errors.New("invalid signature length")
	}

	sig := [SignatureSize]byte(b)
	if !curve.ValidSignature(sig) {
		return nil, errors.New("noncanonical signature")
	}

	return &Signature{data: sig}, nil
}

// Serialize returns a copy of the wire signature.
func (s Signature) Serialize() []byte {
	return s.data[:]
}

// IsEqual compares the complete signatures.
func (s *Signature) IsEqual(other *Signature) bool {
	return s != nil && other != nil && s.data == other.data
}

// Verify checks the signature using the even lift of the public key.
func (s *Signature) Verify(msg []byte, pub *p521.PublicKey) bool {
	x := SerializePubKey(pub)
	return s != nil && x != nil &&
		curve.ShakeProfile().Verify([66]byte(x), msg, s.data)
}

type signOptions struct {
	aux [32]byte
}

// SignOption configures nonce derivation.
type SignOption func(*signOptions)

// CustomNonce mixes auxiliary randomness into the deterministic transcript.
// These bytes never serve directly as the signing scalar.
func CustomNonce(aux [32]byte) SignOption {
	return func(o *signOptions) { o.aux = aux }
}

// Sign signs the exact message bytes and checks the result before returning.
// Without CustomNonce the auxiliary input consists of 32 zero bytes.
func Sign(key *p521.PrivateKey, msg []byte, opts ...SignOption) (*Signature, error) {
	if key == nil {
		return nil, errors.New("missing private key")
	}

	var o signOptions
	for _, opt := range opts {
		opt(&o)
	}

	d := [66]byte(key.Serialize())
	sig, ok := curve.ShakeProfile().Sign(d, msg, o.aux)
	if !ok {
		return nil, errors.New("unable to sign message")
	}

	return &Signature{data: sig}, nil
}
