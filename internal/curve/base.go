package curve

// generatorRows holds the positive multiples of 32^i G in row i.
// Build the rows once from G so the table needs no separate parameters.
// After package initialization the table is read-only.
var generatorRows = buildRows()

func buildRows() *[105][16]point {
	rows := new([105][16]point)
	p := basePoint()
	for i := 0; i < 105; i++ {
		rows[i][0] = p
		for j := 1; j < 8; j++ {
			rows[i][2*j-1] = rows[i][j-1].double()
			rows[i][2*j] = rows[i][2*j-1].add(p)
		}

		// The sixteenth multiple gives the next row after one doubling.
		rows[i][15] = rows[i][7].double()
		p = rows[i][15].double()
	}

	return rows
}

// signedDigit borrows the top bit of each five-bit group as a carry
// into the next group. The resulting digits lie between -16 and 16.
func signedDigit(k scalar, offset int, carry uint64) (uint64, uint64) {
	word, shift := offset/64, uint(offset%64)
	digit := k[word] >> shift
	if shift > 59 {
		// Only the public window position determines this extra load.
		digit |= k[word+1] << (64 - shift)
	}

	digit &= 31
	sign := digit >> 4
	magnitude := digit + carry
	return chooseWord(magnitude, 32-magnitude, sign), sign
}

// lookupBase scans all sixteen positive multiples. Zero leaves the
// identity in place. Only Y changes when the digit is negative.
func lookupBase(row *[16]point, magnitude, sign uint64) point {
	r := infinity()
	for i := 0; i < 16; i++ {
		match := ((magnitude ^ uint64(i+1)) - 1) >> 63
		for j := 0; j < 9; j++ {
			r.x[j] = chooseWord(r.x[j], row[i].x[j], match)
			r.y[j] = chooseWord(r.y[j], row[i].y[j], match)
			r.z[j] = chooseWord(r.z[j], row[i].z[j], match)
		}
	}

	neg := field{}.sub(r.y)
	for j := 0; j < 9; j++ {
		r.y[j] = chooseWord(r.y[j], neg[j], sign)
	}

	return r
}

// mulBase sums the weighted digits directly. The last group contains
// just bit 520 and the incoming carry, so no carry escapes the loop.
func mulBase(k scalar) point {
	r := infinity()
	var carry uint64
	for i := 0; i < 105; i++ {
		magnitude, sign := signedDigit(k, 5*i, carry)
		r = r.add(lookupBase(&generatorRows[i], magnitude, sign))
		carry = sign
	}

	return r
}
