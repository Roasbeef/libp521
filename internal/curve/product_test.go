package curve

import (
	"math/bits"
	"math/rand/v2"
	"testing"
)

// mulLoop and squareLoop retain the loop schedules as reference implementations.
func (x field) mulLoop(y field) field {
	var t [18]uint64
	for i := 0; i < 9; i++ {
		var c uint64
		for j := 0; j < 9; j++ {
			c, t[i+j] = mac(x[i], y[j], t[i+j], c)
		}
		t[i+9] = c
	}

	return reduceLoop(&t)
}

// squareLoop computes the 36 off-diagonal products once, doubles their
// sum, then adds the nine diagonal products in one carry chain.
func (x field) squareLoop() field {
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

	return reduceLoop(&t)
}

// TestProducts compares the expanded schedules with the original loops.
func TestProducts(t *testing.T) {
	rng := rand.New(rand.NewPCG(521, 9))
	max := prime()
	max[0]--
	inputs := []field{{}, {1}, max, {8: 256}}
	for i := 0; i < 64; i++ {
		var x field
		for j := range x {
			x[j] = rng.Uint64()
		}
		x[8] &= topMask
		inputs = append(inputs, x)
	}

	for i, x := range inputs {
		if x.square() != x.squareLoop() {
			t.Fatalf("square %d", i)
		}
		for j, y := range inputs {
			if x.add(y) != x.addLoop(y) {
				t.Fatalf("sum %d,%d", i, j)
			}

			if x.mul(y) != x.mulLoop(y) {
				t.Fatalf("product %d,%d", i, j)
			}
		}
	}
}

func BenchmarkSquareLoop(b *testing.B) {
	x := field{7, 8: 1}
	for b.Loop() {
		x = x.squareLoop()
	}
}

func BenchmarkMulLoop(b *testing.B) {
	x := field{7, 8: 1}
	for b.Loop() {
		x = x.mulLoop(x)
	}
}

// addLoop also accepts one operand equal to p. This lets sub use p-y
// even when y is zero, and lets reduce use an all-ones low half.
func (x field) addLoop(y field) (z field) {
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

// reduceLoop splits the product at bit 521. The last occupied word, t[16], holds at
// most 18 bits, so the last high limb needs no following word.
func reduceLoop(t *[18]uint64) field {
	var lo, hi field
	for i := 0; i < 8; i++ {
		lo[i] = t[i]
		hi[i] = t[i+8]>>9 | t[i+9]<<55
	}

	lo[8] = t[8] & topMask
	hi[8] = t[16] >> 9
	return lo.addLoop(hi)
}

// TestFieldAliases exercises the in-place calls used by add, double and finish.
func TestFieldAliases(t *testing.T) {
	max := prime()
	max[0]--
	inputs := []field{{}, {1}, {0: ^uint64(0), 8: 255}, max, curveB()}
	for i, x := range inputs {
		d, twice := x, max
		d.addTo(&d, &d)
		twice.addTo(&x, &x)
		if d != x.addLoop(x) || twice != d || x != inputs[i] {
			t.Fatalf("double %d", i)
		}
		for j, y := range inputs {
			sum, left, right := x, x, y
			sum.addTo(&sum, &y)
			left.subTo(&left, &y)
			right.subTo(&x, &right)
			if x != inputs[i] || y != inputs[j] {
				t.Fatalf("modified input %d,%d", i, j)
			}
			if left[8] > topMask || left == prime() {
				t.Fatalf("noncanonical difference %d,%d", i, j)
			}
			if sum != x.addLoop(y) || left != right || left.addLoop(y) != x {
				t.Fatalf("in-place arithmetic %d,%d", i, j)
			}
		}
	}
}
