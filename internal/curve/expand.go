package curve

import (
	"crypto/sha3"
	"encoding/binary"
)

// A Profile binds an expansion algorithm to its transcript identifier.
// Every field has an explicit length, including the profile and purpose.
type Profile struct {
	id     string
	expand func([]byte, int) []byte
}

// ShakeProfile selects the transcript used by the draft specifications.
func ShakeProfile() Profile {
	return Profile{"SHAKE256", sha3.SumSHAKE256}
}

func frame(dst, data []byte) []byte {
	dst = binary.BigEndian.AppendUint64(dst, uint64(len(data)))
	return append(dst, data...)
}

// Expand frames each input and binds the profile, purpose and output size.
func (s Profile) Expand(size int, purpose string, parts ...[]byte) []byte {
	buf := frame(nil, []byte("libp521/v6"))
	buf = frame(buf, []byte(s.id))
	buf = frame(buf, []byte(purpose))
	buf = binary.BigEndian.AppendUint64(buf, uint64(size))
	for _, p := range parts {
		buf = frame(buf, p)
	}

	return s.expand(buf, size)
}

const wideSize = 66

// reduceWide folds the seven high bits of a 528-bit draw back into
// the low 521 bits. For x = lo + h*2^521, the residue is the same as
// lo + h*(2^521-n). The gap fits in five words and h is at most 127,
// so the product fits in five words as well.
//
// The sum is below 2n even when lo is at least n. The single masked
// subtraction in add therefore produces a canonical scalar.
func reduceWide(buf [wideSize]byte) scalar {
	var lo, fold scalar
	for i := 0; i < 8; i++ {
		lo[i] = binary.BigEndian.Uint64(buf[58-8*i:])
	}
	top := uint64(binary.BigEndian.Uint16(buf[:2]))
	lo[8] = top & 511

	h := top >> 9
	gap := power521()
	var c uint64
	c, fold[0] = mac(gap[0], h, 0, 0)
	c, fold[1] = mac(gap[1], h, 0, c)
	c, fold[2] = mac(gap[2], h, 0, c)
	c, fold[3] = mac(gap[3], h, 0, c)
	_, fold[4] = mac(gap[4], h, 0, c)

	return lo.add(fold)
}

// maskedScalar keeps the low 521 bits of a big-endian draw. Since
// 2^521 < 2n, adding zero canonicalizes it with one masked subtraction.
func maskedScalar(buf [wideSize]byte) scalar {
	var lo scalar
	for i := 0; i < 8; i++ {
		lo[i] = binary.BigEndian.Uint64(buf[58-8*i:])
	}
	lo[8] = uint64(binary.BigEndian.Uint16(buf[:2])) & topMask

	return lo.add(scalar{})
}

func (s Profile) hashScalar(purpose string, parts ...[]byte) scalar {
	return maskedScalar([wideSize]byte(s.Expand(wideSize, purpose, parts...)))
}
