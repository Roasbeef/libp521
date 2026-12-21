package p521

import (
	"errors"

	"github.com/roasbeef/libp521/internal/curve"
)

// SharedSecretBytesLen is the size of an ECDH result.
const SharedSecretBytesLen = 66

// ECDH returns the shared point of k and pub in packed form: the x
// coordinate with the parity of y in the high bit.
//
// Standard ECDH returns the x coordinate alone, which is this result with
// that bit cleared. We keep the bit because P and -P share an x coordinate.
// With x alone, anyone who negates a peer's public key leaves the secret as
// it was.
//
// The result isn't uniform. Pass it through a key derivation function along
// with the public keys, never use it as a key.
func (k *PrivateKey) ECDH(pub *PublicKey) ([]byte, error) {
	if k == nil || pub == nil {
		return nil, errors.New("missing ECDH key")
	}

	secret, ok := curve.SharedPoint(k.key, pub.key)
	if !ok {
		return nil, errors.New("invalid ECDH key")
	}

	return secret[:], nil
}
