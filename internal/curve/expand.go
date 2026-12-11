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
	buf := frame(nil, []byte("libp521/v1"))
	buf = frame(buf, []byte(s.id))
	buf = frame(buf, []byte(purpose))
	buf = binary.BigEndian.AppendUint64(buf, uint64(size))
	for _, p := range parts {
		buf = frame(buf, p)
	}

	return s.expand(buf, size)
}

const wideSize = 98

// reduceWide consumes 784 bits in big-endian order. After each bit the
// accumulator is the residue of the prefix processed so far.
func reduceWide(buf [wideSize]byte) (z scalar) {
	for i := 0; i < wideSize; i++ {
		for j := 7; j >= 0; j-- {
			z = z.add(z).add(scalar{uint64(buf[i] >> uint(j) & 1)})
		}
	}

	return z
}

func (s Profile) hashScalar(purpose string, parts ...[]byte) scalar {
	return reduceWide([wideSize]byte(s.Expand(wideSize, purpose, parts...)))
}
