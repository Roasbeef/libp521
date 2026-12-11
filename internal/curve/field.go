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

// add also accepts one operand equal to p. This lets sub use p-y
// even when y is zero, and lets reduce use an all-ones low half.
func (x field) add(y field) (z field) {
	c := uint64(1)
	for i := 0; i < 9; i++ {
		z[i], c = bits.Add64(x[i], y[i], c)
	}

	// A carry past bit 520 cancels the initial increment modulo p.
	borrow := correction(z[8])
	z[8] &= topMask
	for i := 0; i < 9; i++ {
		z[i], borrow = bits.Sub64(z[i], 0, borrow)
	}

	return z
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

// reduce splits the product at bit 521. The last occupied word, t[16], holds at
// most 18 bits, so the last high limb needs no following word.
func reduce(t *[18]uint64) field {
	var lo, hi field
	for i := 0; i < 8; i++ {
		lo[i] = t[i]
		hi[i] = t[i+8]>>9 | t[i+9]<<55
	}

	lo[8] = t[8] & topMask
	hi[8] = t[16] >> 9
	return lo.add(hi)
}

func (x field) mul(y field) field {
	var t [18]uint64
	for i := 0; i < 9; i++ {
		var c uint64
		for j := 0; j < 9; j++ {
			c, t[i+j] = mac(x[i], y[j], t[i+j], c)
		}
		t[i+9] = c
	}

	return reduce(&t)
}

// square computes the 36 off-diagonal products once, doubles their
// sum, then adds the nine diagonal products in one carry chain.
func (x field) square() field {
	var t [18]uint64
	for i := 0; i < 8; i++ {
		var c uint64
		for j := i + 1; j < 9; j++ {
			c, t[i+j] = mac(x[i], x[j], t[i+j], c)
		}
		t[i+9] = c
	}

	var c uint64
	for i := 0; i < 18; i++ {
		t[i], c = bits.Add64(t[i], t[i], c)
	}

	// The doubled sum is at most x², so its final carry is zero.
	for i := 0; i < 9; i++ {
		hi, lo := bits.Mul64(x[i], x[i])
		t[2*i], c = bits.Add64(t[2*i], lo, c)
		t[2*i+1], c = bits.Add64(t[2*i+1], hi, c)
	}

	return reduce(&t)
}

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
