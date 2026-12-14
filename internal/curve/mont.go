package curve

// nInv is -1/n modulo 2^64. The low word of n is odd.
const nInv uint64 = 0x1d2f5ccd79a995c7

// power521 returns 2^521 mod n, the gap between the order and 2^521.
func power521() scalar {
	return scalar{
		0x449048e16ec79bf7, 0xc44a36477663b851, 0x8033feb708f65a2f,
		0xae79787c40d06994, 0x5,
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
