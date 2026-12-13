// Package bip32 implements the experimental P-521 derivation tree.
package bip32

import (
	"encoding/binary"
	"errors"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/internal/curve"
)

// HardenedKeyStart is the first index requiring the parent secret.
const HardenedKeyStart uint32 = 1 << 31

// ExtendedKey holds the 67-byte key data and the chain code for one node.
// A private scalar starts with a zero padding byte. A public point starts
// with 02 or 03. Neutering replaces the entire key field.
type ExtendedKey struct {
	key   [67]byte
	chain [64]byte
}

// split squeezes 162 bytes in one call. The first 98 bytes give us
// 784 bits to reduce modulo the 521-bit group order. The last 64 bytes
// become the chain code without any reduction.
//
// Expand length-prefixes each input and commits to the output length.
// Two shorter calls would produce a different tree.
func split(s curve.Profile, tag string, fields ...[]byte) ([66]byte, [64]byte) {
	stream := s.Expand(98+64, tag, fields...)
	scalar := curve.ReduceWide([98]byte(stream[:98]))

	return scalar, [64]byte(stream[98:])
}

// privateKey encodes a reduced scalar. Both the root and a private child
// must exclude zero, though a child tweak of zero is allowed.
func privateKey(d [66]byte, chain [64]byte) (*ExtendedKey, error) {
	if d == ([66]byte{}) {
		return nil, errors.New("invalid zero private key")
	}

	node := &ExtendedKey{chain: chain}
	copy(node.key[1:], d[:])

	return node, nil
}

// NewMaster derives the root from a 32 to 64 byte seed.
func NewMaster(seed []byte) (*ExtendedKey, error) {
	if len(seed) < 32 || len(seed) > 64 {
		return nil, errors.New("seed must contain 32 to 64 bytes")
	}

	d, chain := split(curve.ShakeProfile(), "hd/master", seed)
	return privateKey(d, chain)
}

// IsPrivate reports whether this node can derive hardened children.
func (k *ExtendedKey) IsPrivate() bool {
	return k != nil && k.key[0] == 0 && k.key != ([67]byte{})
}

// publicKey preserves the sign of the parent. Taking the even lift here
// would give different descendants for every odd parent.
func (k *ExtendedKey) publicKey() ([67]byte, bool) {
	if k == nil {
		return [67]byte{}, false
	}
	if k.key[0] == 0 {
		return curve.PublicKey([66]byte(k.key[1:]))
	}

	return k.key, true
}

// Neuter returns an independent public node with the same chain code.
func (k *ExtendedKey) Neuter() (*ExtendedKey, error) {
	pub, ok := k.publicKey()
	if !ok {
		return nil, errors.New("invalid parent key")
	}

	return &ExtendedKey{key: pub, chain: k.chain}, nil
}

// Derive returns the child at exactly i. An invalid result leaves the
// choice of a new index to the caller.
func (k *ExtendedKey) Derive(i uint32) (*ExtendedKey, error) {
	if k == nil || k.key == ([67]byte{}) {
		return nil, errors.New("invalid parent key")
	}

	// Both normal paths hash the same packed point. Only hardened
	// derivation uses the secret, without its storage padding byte.
	var tag string
	var data []byte
	if i >= HardenedKeyStart {
		if !k.IsPrivate() {
			return nil, errors.New("hardened child requires a private parent")
		}

		tag = "hd/hardened"
		data = k.key[1:]
	} else {
		pub, ok := k.publicKey()
		if !ok {
			return nil, errors.New("invalid parent key")
		}

		tag = "hd/normal"
		packed := curve.Pack(pub)
		data = packed[:]
	}

	index := binary.BigEndian.AppendUint32(nil, i)
	tweak, chain := split(
		curve.ShakeProfile(), tag, k.chain[:], data, index,
	)

	// The same tweak gives (d+t) mod n on the private side and P+tG
	// on the public side. Both fail when the child point is infinity.
	if k.IsPrivate() {
		d, ok := curve.AddScalars([66]byte(k.key[1:]), tweak)
		if !ok {
			return nil, errors.New("invalid private scalar")
		}

		return privateKey(d, chain)
	}

	pub, ok := curve.AddGenerator(k.key, tweak)
	if !ok {
		return nil, errors.New("invalid public child")
	}

	return &ExtendedKey{key: pub, chain: chain}, nil
}

// ChainCode returns an independent copy of the 64-byte chain code.
func (k *ExtendedKey) ChainCode() []byte {
	if k == nil {
		return nil
	}

	chain := k.chain
	return chain[:]
}

// ECPrivKey extracts the private scalar when available.
func (k *ExtendedKey) ECPrivKey() (*p521.PrivateKey, error) {
	if !k.IsPrivate() {
		return nil, errors.New("private key unavailable")
	}

	return p521.ParsePrivateKey(k.key[1:])
}

// ECPubKey returns the full public point, including its parity.
func (k *ExtendedKey) ECPubKey() (*p521.PublicKey, error) {
	p, ok := k.publicKey()
	if !ok {
		return nil, errors.New("invalid parent key")
	}

	return p521.ParsePubKey(p[:])
}
