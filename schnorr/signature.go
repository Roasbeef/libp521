// Package schnorr implements the experimental packed-point P-521 signature draft.
package schnorr

import (
	"errors"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/internal/curve"
)

const (
	PubKeyBytesLen = 66
	SignatureSize  = 131
)

// ParsePubKey decodes a packed public key, preserving its parity.
func ParsePubKey(b []byte) (*p521.PublicKey, error) {
	return p521.ParsePacked(b)
}

// SerializePubKey encodes both coordinates in 66 bytes.
func SerializePubKey(p *p521.PublicKey) []byte {
	return p.SerializePacked()
}

// Signature keeps the packed nonce and response separate until serialization.
type Signature struct {
	data [132]byte
}

// ParseSignature enforces the field and scalar bounds independently.
func ParseSignature(b []byte) (*Signature, error) {
	if len(b) != SignatureSize {
		return nil, errors.New("invalid signature length")
	}

	sig := curve.ExpandSignature([SignatureSize]byte(b))
	if !curve.ValidSignature(sig) {
		return nil, errors.New("noncanonical signature")
	}

	return &Signature{data: sig}, nil
}

// Serialize returns a copy of the wire signature.
func (s Signature) Serialize() []byte {
	wire := curve.Compact(s.data)
	return wire[:]
}

// IsEqual compares the complete signatures.
func (s *Signature) IsEqual(other *Signature) bool {
	return s != nil && other != nil && s.data == other.data
}

// Verify checks the signature using the full public key.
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
