package curve

// nInv is -1/n modulo 2^64. The low word of n is odd.
const nInv uint64 = 0x1d2f5ccd79a995c7

// power1088 returns 2^512 times the Montgomery radix R = 2^576 modulo n.
func power1088() scalar {
	return scalar{
		0x1163115a61c64ca7, 0x18354a564374a642, 0x5d4dd6d30791d9dc,
		0x4fb35b72d3402705, 0xcff3d142b7756e3a, 0x5bcc6d61a8e567bc,
		0x2d8e03d1492d0d45, 0x5b5a3afe8c44383d, 0x19a,
	}
}

// power1152 returns R squared modulo n.
func power1152() scalar {
	return scalar{
		0x137cd04dcf15dd04, 0xf707badce5547ea3, 0x12a78d38794573ff,
		0xd3721ef557f75e06, 0xdd6e23d82e49c7db, 0xcff3d142b7756e3e,
		0x5bcc6d61a8e567bc, 0x2d8e03d1492d0d45, 0x3d,
	}
}

// mont returns a*b/R modulo n for reduced inputs. It uses the optimized
// CIOS loop of Botrel and El Housni, Algorithm 2, TCHES 2023(3).
func mont(a, b scalar) (t scalar) {
	n := order()
	for i := 0; i < 9; i++ {
		// Accumulate the product with the next word of b.
		var high uint64
		for j := 0; j < 9; j++ {
			high, t[j] = mac(a[j], b[i], t[j], high)
		}

		// Adding m*n clears the low word. Store each subsequent
		// word one position lower to divide the sum by 2^64.
		m := t[0] * nInv
		carry, _ := mac(n[0], m, t[0], 0)
		for j := 1; j < 9; j++ {
			carry, t[j-1] = mac(n[j], m, t[j], carry)
		}

		// The top words of a and n are at most 511, so each
		// carry is at most 512 and their sum fits in one word.
		t[8] = high + carry
	}

	// Each step preserves t < a + n, so one subtraction suffices.
	d, borrow := t.minus(n)
	return d.choose(t, borrow)
}
