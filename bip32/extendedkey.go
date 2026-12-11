// Package bip32 implements the experimental P-521 derivation tree.
package bip32

import (
	"errors"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/internal/curve"
)

// HardenedKeyStart is the first index requiring the parent secret.
const HardenedKeyStart uint32 = 1 << 31

// ExtendedKey holds one node. A neutered node has no reference to its secret.
type ExtendedKey struct {
	priv *curve.PrivateNode
	pub  curve.PublicNode
}

// NewMaster derives the root from a 32 to 64 byte seed.
func NewMaster(seed []byte) (*ExtendedKey, error) {
	root, ok := curve.ShakeProfile().Master(seed)
	if !ok {
		return nil, errors.New("invalid master seed or scalar")
	}

	return &ExtendedKey{priv: &root}, nil
}

// IsPrivate reports whether this node can derive hardened children.
func (k *ExtendedKey) IsPrivate() bool {
	return k != nil && k.priv != nil
}

// Neuter returns an independent public node with the same chain code.
func (k *ExtendedKey) Neuter() (*ExtendedKey, error) {
	if k.IsPrivate() {
		return &ExtendedKey{pub: k.priv.Public()}, nil
	}

	if k == nil || k.pub == (curve.PublicNode{}) {
		return nil, errors.New("invalid public node")
	}

	return &ExtendedKey{pub: k.pub}, nil
}

// Derive uses exactly the requested index. The caller chooses whether to
// advance to another index if the child is invalid.
func (k *ExtendedKey) Derive(i uint32) (*ExtendedKey, error) {
	suite := curve.ShakeProfile()
	if k.IsPrivate() {
		child, ok := suite.PrivateChild(*k.priv, i)
		if !ok {
			return nil, errors.New("invalid private child")
		}

		return &ExtendedKey{priv: &child}, nil
	}

	if k == nil || i >= HardenedKeyStart {
		return nil, errors.New("private parent required")
	}

	child, ok := suite.PublicChild(k.pub, i)
	if !ok {
		return nil, errors.New("invalid public child")
	}

	return &ExtendedKey{pub: child}, nil
}

// ChainCode returns an independent copy of the 64-byte chain code.
func (k *ExtendedKey) ChainCode() []byte {
	if k.IsPrivate() {
		_, c := k.priv.Bytes()
		return c[:]
	}

	_, c := k.pub.Bytes()
	return c[:]
}

// ECPrivKey extracts the private scalar when available.
func (k *ExtendedKey) ECPrivKey() (*p521.PrivateKey, error) {
	if !k.IsPrivate() {
		return nil, errors.New("private key unavailable")
	}

	d, _ := k.priv.Bytes()
	return p521.ParsePrivateKey(d[:])
}

// ECPubKey returns the full public point, including its parity.
func (k *ExtendedKey) ECPubKey() (*p521.PublicKey, error) {
	n, err := k.Neuter()
	if err != nil {
		return nil, err
	}

	p, _ := n.pub.Bytes()
	return p521.ParsePubKey(p[:])
}
