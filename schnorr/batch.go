package schnorr

import (
	"errors"
	"io"

	"github.com/roasbeef/libp521"
	"github.com/roasbeef/libp521/internal/curve"
)

// BatchItem associates a signature with its full public key and exact message.
// A nil Message denotes the empty message.
type BatchItem struct {
	PubKey    *p521.PublicKey
	Message   []byte
	Signature *Signature
}

// BatchVerify checks a nonempty batch of signatures. A singleton uses Verify.
// Larger batches require a fresh, independent cryptographic random stream.
// The verifier consumes 66 bytes per additional signature. Missing randomness,
// read failures and invalid draws return an error.
//
// A false result with no error rejects the batch. Verify each item separately
// to locate a failure. Acceptance is probabilistic for batches of size two
// or more. This variable-time operation is only for public inputs.
func BatchVerify(items []BatchItem, rand io.Reader) (bool, error) {
	switch len(items) {
	case 0:
		return false, nil
	case 1:
		item := items[0]
		return item.Signature.Verify(item.Message, item.PubKey), nil
	}

	// Fix every equation before asking for the first weight. In particular,
	// the reader cannot change a later message after seeing an earlier draw.
	profile := curve.ShakeProfile()
	rows := make([]curve.Equation, len(items))
	for i, item := range items {
		x := SerializePubKey(item.PubKey)
		if x == nil || item.Signature == nil {
			return false, nil
		}

		row, ok := profile.PrepareEquation(
			[66]byte(x), item.Message, item.Signature.data,
		)
		if !ok {
			return false, nil
		}

		rows[i] = row
	}

	if rand == nil {
		return false, errors.New("missing batch randomness")
	}

	// The first weight is one. As in NewPrivateKey, fail on an invalid
	// draw instead of looping indefinitely on a broken source.
	weights := make([][66]byte, len(rows))
	weights[0][65] = 1
	for i := 1; i < len(rows); i++ {
		var buf [66]byte
		if _, err := io.ReadFull(rand, buf[:]); err != nil {
			return false, err
		}

		buf[0] &= 1
		if buf == ([66]byte{}) || !curve.ValidScalar(buf) {
			return false, errors.New("invalid batch coefficient")
		}

		weights[i] = buf
	}

	return curve.CheckBatchNonConst(rows, weights), nil
}
