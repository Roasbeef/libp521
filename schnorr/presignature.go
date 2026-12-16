package schnorr

import (
	"errors"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/internal/curve"
)

// Adaptor signatures live beside the ordinary signer because the completed
// output is an ordinary Signature, checked by the unchanged Verify. The
// pre-signature itself is a separate type so it cannot be mistaken for one.

// PreSignatureSize is a packed nonce point followed by a response.
const PreSignatureSize = 132

// PreSignature encodes pack(R) || S(s'), where R = k'G + T is the nonce point
// of the completed signature.
type PreSignature struct {
	data [PreSignatureSize]byte
}

// ParsePreSignature requires a finite packed point and a response
// below the group order.
func ParsePreSignature(b []byte) (*PreSignature, error) {
	if len(b) != PreSignatureSize {
		return nil, errors.New("invalid pre-signature length")
	}

	pre := [PreSignatureSize]byte(b)
	if !curve.ValidSignature(pre) {
		return nil, errors.New("noncanonical pre-signature")
	}

	return &PreSignature{data: pre}, nil
}

// Serialize returns a copy of the wire pre-signature.
func (p PreSignature) Serialize() []byte {
	return p.data[:]
}

// PreSign creates a pre-signature on the exact message bytes under the
// adaptor point T. Anyone who knows t with T = tG can complete it, and the
// completed signature then reveals t. The nonce derivation binds T, so
// pre-signatures under different adaptor points never share a nonce
// derivation. CustomNonce works as it does for Sign.
func PreSign(key *p521.PrivateKey, msg []byte, adaptor *p521.PublicKey,
	opts ...SignOption) (*PreSignature, error) {

	packed := adaptor.SerializePacked()
	if key == nil || packed == nil {
		return nil, errors.New("missing private key or adaptor point")
	}

	var o signOptions
	for _, opt := range opts {
		opt(&o)
	}

	d := [66]byte(key.Serialize())
	t := [66]byte(packed)
	pre, ok := curve.ShakeProfile().PreSign(d, msg, o.aux, t)
	if !ok {
		return nil, errors.New("unable to pre-sign message")
	}

	return &PreSignature{data: pre}, nil
}

// Verify checks the pre-signature against the full public key
// and the adaptor point. Passing this check is what lets the holder of the
// adaptor secret complete it into a signature that Verify accepts.
func (p *PreSignature) Verify(msg []byte, pub, adaptor *p521.PublicKey) bool {
	packed := adaptor.SerializePacked()
	x := SerializePubKey(pub)
	if p == nil || x == nil || packed == nil {
		return false
	}

	t := [66]byte(packed)
	return curve.ShakeProfile().PreVerify([66]byte(x), msg, t, p.data)
}

// Adapt completes the pre-signature with the adaptor secret t. The result
// is valid only if t matches the adaptor point the pre-signature was
// verified against. Check it with Verify before relying on it.
func (p *PreSignature) Adapt(secret *p521.PrivateKey) (*Signature, error) {
	if p == nil || secret == nil {
		return nil, errors.New("missing pre-signature or adaptor secret")
	}

	sig, ok := curve.Adapt(p.data, [66]byte(secret.Serialize()))
	if !ok {
		return nil, errors.New("unable to adapt pre-signature")
	}

	return &Signature{data: sig}, nil
}

// AdaptVerified completes the pre-signature like Adapt, but first requires
// that the secret multiplies G to the adaptor point, and returns the
// signature only if Verify accepts it for the message and public key.
func (p *PreSignature) AdaptVerified(secret *p521.PrivateKey, msg []byte,
	pub, adaptor *p521.PublicKey) (*Signature, error) {

	packed := adaptor.SerializePacked()
	x := SerializePubKey(pub)
	if p == nil || secret == nil || x == nil || packed == nil {
		return nil, errors.New("missing completion input")
	}

	sig, ok := curve.ShakeProfile().AdaptVerified([66]byte(x), msg,
		[66]byte(packed), p.data,
		[66]byte(secret.Serialize()))
	if !ok {
		return nil, errors.New("completed signature does not verify")
	}

	return &Signature{data: sig}, nil
}

// Extract recovers the adaptor secret from the pre-signature and the
// signature completed from it. It fails unless the recovered scalar
// multiplies G to the given adaptor point.
func (p *PreSignature) Extract(sig *Signature,
	adaptor *p521.PublicKey) (*p521.PrivateKey, error) {

	packed := adaptor.SerializePacked()
	if p == nil || sig == nil || packed == nil {
		return nil, errors.New("missing extraction input")
	}

	t := [66]byte(packed)
	secret, ok := curve.Extract(p.data, sig.data, t)
	if !ok {
		return nil, errors.New("signature does not reveal the adaptor secret")
	}

	return p521.ParsePrivateKey(secret[:])
}
