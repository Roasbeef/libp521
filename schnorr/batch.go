package schnorr

import (
	"crypto/sha256"
	"crypto/sha3"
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
// With a nil reader, the ordered batch determines the 128-bit weights.
// A non-nil reader selects independent 66-byte draws as in draft 6.
// Read failures and invalid draws return an error.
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
	rows := make([]curve.Equation, len(items))
	for i, item := range items {
		x := SerializePubKey(item.PubKey)
		if x == nil || item.Signature == nil {
			return false, nil
		}

		row, ok := curve.PrepareEquation(
			[66]byte(x), item.Message, item.Signature.data,
		)
		if !ok {
			return false, nil
		}

		rows[i] = row
	}

	if rand == nil {
		return curve.CheckBatchNonConst(rows, deterministicWeights(items)), nil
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

// deterministicWeights follows the draft's column order. Each verifier
// chooses its generator. Here SHAKE256 expands the SHA256 seed into
// big-endian 128-bit integers, including zero. The first weight is one.
func deterministicWeights(items []BatchItem) [][66]byte {
	h := sha256.New()
	for _, item := range items {
		h.Write(SerializePubKey(item.PubKey))
	}
	for _, item := range items {
		h.Write(item.Message)
	}
	for _, item := range items {
		h.Write(item.Signature.Serialize())
	}

	stream := sha3.NewSHAKE256()
	stream.Write(h.Sum(nil))
	weights := make([][66]byte, len(items))
	weights[0][65] = 1
	for i := 1; i < len(items); i++ {
		stream.Read(weights[i][50:])
	}
	return weights
}
