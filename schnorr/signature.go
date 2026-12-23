// Package schnorr implements the experimental Waystone P-521 signature draft.
package schnorr

import (
	"errors"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/internal/curve"
)

const (
	PrivKeyBytesLen = 66
	PubKeyBytesLen  = 66
	SignatureSize   = 131
)

// ParsePrivateKey decodes a typed secret scalar. The root package
// validates the raw integer and rejects zero and values at least n.
func ParsePrivateKey(b []byte) (*p521.PrivateKey, error) {
	if len(b) != PrivKeyBytesLen || (b[0] != 0x10 && b[0] != 0x14) {
		return nil, errors.New("invalid Schnorr private key encoding")
	}
	raw := [PrivKeyBytesLen]byte(b)
	raw[0] = (raw[0] >> 2) & 1
	return p521.ParsePrivateKey(raw[:])
}

// SerializePrivateKey returns encscalar(d). PrivateKey.Serialize continues
// to return the raw integer used by wallets and the signing mask.
func SerializePrivateKey(k *p521.PrivateKey) []byte {
	if k == nil {
		return nil
	}
	raw := k.Serialize()
	if [PrivKeyBytesLen]byte(raw) == ([PrivKeyBytesLen]byte{}) {
		return nil
	}
	raw[0] = 0x10 | raw[0]<<2
	return raw
}

// ParsePubKey decodes a typed Schnorr point and checks its curve equation.
func ParsePubKey(b []byte) (*p521.PublicKey, error) {
	if len(b) != PubKeyBytesLen {
		return nil, errors.New("invalid Schnorr public key length")
	}
	sec, ok := curve.DecodePoint([PubKeyBytesLen]byte(b))
	if !ok {
		return nil, errors.New("invalid Schnorr point header")
	}
	return p521.ParsePubKey(sec[:])
}

// SerializePubKey encodes a finite point with its Y parity in bit one.
func SerializePubKey(p *p521.PublicKey) []byte {
	if p == nil {
		return nil
	}
	sec := [67]byte(p.SerializeCompressed())
	if sec[0] == 0 {
		return nil
	}
	pk := curve.EncodePoint(sec)
	return pk[:]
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

	sig, ok := curve.ExpandSignature([SignatureSize]byte(b))
	if !ok {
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
		curve.Verify([66]byte(x), msg, s.data)
}

type signOptions struct {
	aux    [32]byte
	expand curve.NonceXOF
}

// SignOption configures nonce derivation.
type SignOption func(*signOptions)

// CustomNonce mixes auxiliary randomness into the deterministic transcript.
// These bytes never serve directly as the signing scalar.
func CustomNonce(aux [32]byte) SignOption {
	return func(o *signOptions) { o.aux = aux }
}

// WithCSHAKE128 selects the draft's alternative mask and nonce expansion.
// The signature format and SHA256 challenge stay the same.
func WithCSHAKE128() SignOption {
	return func(o *signOptions) { o.expand = curve.CSHAKE128 }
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
	sig, ok := o.expand.Sign(d, msg, o.aux)
	if !ok {
		return nil, errors.New("unable to sign message")
	}

	return &Signature{data: sig}, nil
}
