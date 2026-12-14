package curve

import "math/bits"

// A scalar represents an integer in [0,n). The group order n differs from p.
type scalar [9]uint64

func order() scalar {
	return scalar{
		0xbb6fb71e91386409, 0x3bb5c9b8899c47ae, 0x7fcc0148f709a5d0,
		0x51868783bf2f966b, 0xfffffffffffffffa, ^uint64(0),
		^uint64(0), ^uint64(0), 0x1ff,
	}
}

func (a scalar) bytes() [66]byte {
	return field(a).bytes()
}

func parseScalar(buf [66]byte) (scalar, bool) {
	x, ok := decode(buf)
	a := scalar(x)
	_, borrow := a.minus(order())
	if !ok || borrow == 0 {
		return scalar{}, false
	}

	return a, true
}

func (a scalar) minus(b scalar) (z scalar, borrow uint64) {
	for i := 0; i < 9; i++ {
		z[i], borrow = bits.Sub64(a[i], b[i], borrow)
	}

	return z, borrow
}

// chooseWord selects b when bit is one and a when it is zero.
func chooseWord(a, b, bit uint64) uint64 {
	return a ^ ((a ^ b) & (0 - bit))
}

func (a scalar) choose(b scalar, bit uint64) (z scalar) {
	for i := 0; i < 9; i++ {
		z[i] = chooseWord(a[i], b[i], bit)
	}

	return z
}

// add requires a+b < 2n. This also covers the low part of an XOF
// draw before reduction, which can be slightly larger than n.
func (a scalar) add(b scalar) (z scalar) {
	var c uint64
	for i := 0; i < 9; i++ {
		z[i], c = bits.Add64(a[i], b[i], c)
	}

	d, borrow := z.minus(order())
	return d.choose(z, borrow)
}

func (a scalar) neg() scalar {
	d, _ := order().minus(a)
	return d.add(scalar{})
}

func (a scalar) bit(i int) uint64 {
	return (a[i/64] >> uint(i%64)) & 1
}

// mul returns the product in the ordinary scalar representation. The
// first product introduces a factor of R, which the second cancels.
func (a scalar) mul(b scalar) scalar {
	return mont(mont(a, power1152()), b)
}
