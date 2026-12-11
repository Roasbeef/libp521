// Package curve contains experimental arithmetic for secp521r1.
package curve

import (
	"encoding/binary"
	"math/bits"
)

// A field element represents an integer in [0, 2^521-1), low word first.
type field [9]uint64

const topMask = (1 << 9) - 1

// decode rejects noncanonical inputs, including the prime itself.
func decode(in [66]byte) (field, bool) {
	var x field
	x[8] = uint64(binary.BigEndian.Uint16(in[:2]))
	for i := 0; i < 8; i++ {
		x[i] = binary.BigEndian.Uint64(in[58-8*i:])
	}

	if x[8] > topMask || x == prime() {
		return field{}, false
	}

	return x, true
}

func prime() field {
	const full = ^uint64(0)
	return field{full, full, full, full, full, full, full, full, topMask}
}

func (x field) bytes() (out [66]byte) {
	binary.BigEndian.PutUint16(out[:2], uint16(x[8]))
	for i := 0; i < 8; i++ {
		binary.BigEndian.PutUint64(out[58-8*i:], x[i])
	}

	return out
}

// correction tells us whether to undo the increment in add.
// The top word of the incremented sum has at most ten bits.
func correction(top uint64) uint64 {
	return 1 - (top >> 9)
}

func (x field) sub(y field) field {
	for i := 0; i < 8; i++ {
		y[i] = ^y[i]
	}

	y[8] ^= topMask
	return x.add(y)
}

// mac fits because (2^64-1)^2 + 2*(2^64-1) = 2^128-1.
func mac(a, b, t, c uint64) (uint64, uint64) {
	hi, lo := bits.Mul64(a, b)
	lo, k := bits.Add64(lo, t, 0)
	hi += k
	lo, k = bits.Add64(lo, c, 0)
	return hi + k, lo
}

//go:generate go run gen.go

func (x field) squares(n int) field {
	for i := 0; i < n; i++ {
		x = x.square()
	}

	return x
}

// inverse raises x to p-2. Zero maps to zero. Each step appends a
// block of ones to the binary exponent, ending with 519 ones and 01.
func (x field) inverse() field {
	x2 := x.square().mul(x)
	x4 := x2.squares(2).mul(x2)
	z := x4
	for n := 4; n < 512; n *= 2 {
		z = z.squares(n).mul(z)
	}

	z = z.squares(4).mul(x4)
	z = z.squares(2).mul(x2)
	z = z.square().mul(x)
	return z.squares(2).mul(x)
}
