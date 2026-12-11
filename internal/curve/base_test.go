package curve

import "testing"

// TestGeneratorRows checks every row using only the complete addition
// formula. Each iteration ends with the generator for the next row.
func TestGeneratorRows(t *testing.T) {
	p := basePoint()
	for i := range generatorRows {
		want := p
		for j := 1; j <= 16; j++ {
			got := generatorRows[i][j-1]
			if got.isInfinity() || !got.equal(want) {
				t.Fatalf("wrong multiple in row %d slot %d", i, j)
			}

			want = want.add(p)
		}

		p = generatorRows[i][15].add(generatorRows[i][15])
	}
}

// TestMulBase checks each limb boundary and the single high bit.
func TestMulBase(t *testing.T) {
	inputs := []scalar{{}, {1}, {15}, {16}, {8: 256}, order(), scalar{1}.neg()}
	for i := 1; i < 9; i++ {
		var k scalar
		k[i-1], k[i] = 15<<60, 15
		inputs = append(inputs, k)
	}

	for _, k := range inputs {
		got := mulBase(k)
		if got == (point{}) || !got.equal(basePoint().mulBits(k)) {
			t.Fatalf("wrong fixed-base product for %x", k)
		}
	}
}

func BenchmarkBuildRows(b *testing.B) {
	for b.Loop() {
		buildRows()
	}
}

// TestSignedDigits checks all incoming carries and five-bit values at
// every legal offset. Padding above the 521st bit is zero.
func TestSignedDigits(t *testing.T) {
	for offset := 0; offset <= 520; offset += 5 {
		limit := 32
		if offset == 520 {
			limit = 2
		}

		for d := 0; d < limit; d++ {
			var k scalar
			for j := 0; j < 5; j++ {
				bit := offset + j
				k[bit/64] |= uint64((d>>j)&1) << uint(bit%64)
			}

			for c := 0; c < 2; c++ {
				mag, sign := signedDigit(k, offset, uint64(c))
				if mag > 16 || sign != uint64(d/16) {
					t.Fatalf("out of range at %d for %d+%d", offset, d, c)
				}

				value := int(mag)
				if sign != 0 {
					value = 32 - value
				}
				if value != d+c {
					t.Fatalf("digit at %d gave %d for %d+%d", offset, value, d, c)
				}
			}
		}
	}
}

func TestBaseLookup(t *testing.T) {
	row := &generatorRows[0]
	for d := 0; d <= 16; d++ {
		want := infinity()
		if d != 0 {
			want = row[d-1]
		}

		if lookupBase(row, uint64(d), 0) != want ||
			lookupBase(row, uint64(d), 1) != want.neg() {
			t.Fatalf("lookup mismatch for %d", d)
		}
	}
}
