package curve

import (
	"crypto/sha256"
	"crypto/sha3"
	"encoding"
	"encoding/binary"
	"hash"
)

const schnorrDomain = "secp521r1-schnorr/"

// NonceXOF selects both private expansions. The verifier always computes
// the same tagged SHA256 challenge, regardless of this choice.
type NonceXOF func(tag string, parts ...[]byte) [66]byte

func taggedHash(purpose string) hash.Hash {
	tag := sha256.Sum256([]byte(schnorrDomain + purpose))
	h := sha256.New()
	h.Write(tag[:])
	h.Write(tag[:])

	return h
}

// expandSHA256 implements the draft's cXOF for its only output size.
// The four-byte length describes the input. Save the common state before
// the counter so a long message only needs to be absorbed once.
func expandSHA256(tag string, parts ...[]byte) (out [66]byte) {
	var size uint32
	for _, p := range parts {
		size += uint32(len(p))
	}

	var word [4]byte
	binary.BigEndian.PutUint32(word[:], size)
	h := taggedHash(tag)
	h.Write(word[:])
	for _, p := range parts {
		h.Write(p)
	}

	// SHA256 implements both binary state interfaces. The saved state
	// includes secret input and must remain local to this call.
	state, err := h.(encoding.BinaryMarshaler).MarshalBinary()
	if err != nil {
		panic(err)
	}
	defer clear(state)

	var block [sha256.Size]byte
	for i := range 3 {
		if i != 0 {
			err := h.(encoding.BinaryUnmarshaler).UnmarshalBinary(state)
			if err != nil {
				panic(err)
			}
		}
		binary.BigEndian.PutUint32(word[:], uint32(i))
		h.Write(word[:])
		copy(out[i*sha256.Size:], h.Sum(block[:0]))
	}

	return out
}

// CSHAKE128 uses the full tag as the customization string and leaves the
// function name empty, as specified for the alternative signer.
func CSHAKE128(tag string, parts ...[]byte) (out [66]byte) {
	x := sha3.NewCSHAKE128(nil, []byte(schnorrDomain+tag))
	for _, p := range parts {
		x.Write(p)
	}
	x.Read(out[:])

	return out
}

// nonce binds the mask and the nonce to the public key. Only the nonce
// draw loses its seven high bits. Keep all 66 mask bytes in the XOR.
func (expand NonceXOF) nonce(secret, pk [66]byte, aux [32]byte,
	msg []byte, adaptor *[66]byte) (scalar, bool) {

	// The default cXOF encodes the input length in four bytes. Check
	// before concatenating or narrowing any length, even on 32-bit hosts.
	size := uint64(len(msg)) + 132
	if adaptor != nil {
		size += 66
	}
	if size >= 1<<32 {
		return scalar{}, false
	}
	if expand == nil {
		expand = expandSHA256
	}

	mask := expand("aux", aux[:], pk[:])
	for i := range secret {
		secret[i] ^= mask[i]
	}

	var draw [66]byte
	if adaptor == nil {
		draw = expand("nonce", secret[:], pk[:], msg)
	} else {
		draw = expand("adaptor/nonce", secret[:], pk[:], adaptor[:], msg)
	}

	draw[0] &= 1
	k, ok := parseScalar(draw)
	return k, ok && k != (scalar{})
}
