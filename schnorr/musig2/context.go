// Package musig2 implements two-round signing for the P-521 Schnorr draft.
package musig2

import (
	"bytes"
	"errors"
	"slices"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/internal/curve"
	"github.com/roasbeef/libp521/schnorr"
)

// Context fixes the roster and the position of the local signing key.
type Context struct {
	key   p521.PrivateKey
	keys  [][67]byte
	index int
	group curve.SigningGroup
}

type contextOptions struct {
	keys []*p521.PublicKey
}

// ContextOption configures key aggregation.
type ContextOption func(*contextOptions)

// WithKnownSigners supplies the complete roster, including our own key.
func WithKnownSigners(keys []*p521.PublicKey) ContextOption {
	return func(o *contextOptions) { o.keys = keys }
}

// NewContext copies the compressed keys before applying the optional sort.
// Every signer must use the same order since the weights depend on it.
func NewContext(key *p521.PrivateKey, shouldSort bool,
	opts ...ContextOption) (*Context, error) {

	var o contextOptions
	for _, opt := range opts {
		opt(&o)
	}

	self := key.PubKey()
	if self == nil {
		return nil, errors.New("invalid signing key")
	}

	keys := make([][67]byte, len(o.keys))
	for i, k := range o.keys {
		if k == nil {
			return nil, errors.New("missing signer")
		}

		compressed := [67]byte(k.SerializeCompressed())
		keys[i] = compressed
	}

	if shouldSort {
		slices.SortFunc(keys, func(a, b [67]byte) int {
			return bytes.Compare(a[:], b[:])
		})
	}

	index := slices.Index(keys, [67]byte(self.SerializeCompressed()))
	if index < 0 {
		return nil, errors.New("signing key missing from roster")
	}

	group, ok := curve.ShakeProfile().Group(keys, nil)
	if !ok {
		return nil, errors.New("invalid signer roster")
	}

	return &Context{key: *key, keys: keys, index: index, group: group}, nil
}

// CombinedKey returns the even lift of the aggregate signing key.
func (c *Context) CombinedKey() (*p521.PublicKey, error) {
	// Zero is a valid x coordinate, so the key alone cannot tell us
	// whether this context has a roster.
	if c == nil || len(c.keys) == 0 {
		return nil, errors.New("missing signer roster")
	}

	x := c.group.Key()
	return schnorr.ParsePubKey(x[:])
}

// PubKey returns the local signer.
func (c *Context) PubKey() p521.PublicKey {
	return *c.key.PubKey()
}

// SigningKeys returns independent keys in registration order.
func (c *Context) SigningKeys() []*p521.PublicKey {
	keys := make([]*p521.PublicKey, len(c.keys))
	for i, k := range c.keys {
		keys[i], _ = p521.ParsePubKey(k[:])
	}

	return keys
}

// NumRegisteredSigners includes the local signing key.
func (c *Context) NumRegisteredSigners() int {
	return len(c.keys)
}
