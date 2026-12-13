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
	buf := frame(nil, []byte("libp521/v3"))
	buf = frame(buf, []byte(s.id))
	buf = frame(buf, []byte(purpose))
	buf = binary.BigEndian.AppendUint64(buf, uint64(size))
	for _, p := range parts {
		buf = frame(buf, p)
	}

	return s.expand(buf, size)
}

const wideSize = 98

// reduceWide splits the 784-bit input at a word boundary. The low 512
// bits and high 272 bits both fit below n. Multiplying the high part by
// 2^1088 in mont shifts it left by 1088-576 = 512 bits modulo n.
func reduceWide(buf [wideSize]byte) scalar {
	var hi, lo scalar
	for i := 0; i < 8; i++ {
		lo[i] = binary.BigEndian.Uint64(buf[90-8*i:])
	}
	for i := 0; i < 4; i++ {
		hi[i] = binary.BigEndian.Uint64(buf[26-8*i:])
	}
	hi[4] = uint64(binary.BigEndian.Uint16(buf[:2]))

	return lo.add(mont(hi, power1088()))
}

func (s Profile) hashScalar(purpose string, parts ...[]byte) scalar {
	return reduceWide([wideSize]byte(s.Expand(wideSize, purpose, parts...)))
}
