package curve

import "testing"

// mulBits processes all 521 bits, selecting the sum after each doubling.
func (p point) mulBits(k scalar) point {
	r := infinity()
	for i := 520; i >= 0; i-- {
		r = r.add(r)
		r = r.choose(r.add(p), k.bit(i))
	}

	return r
}

// TestWindow checks every table slot and the boundary between the
// leading bit and the 130 complete windows.
func TestWindow(t *testing.T) {
	g := basePoint()
	var table [16]point
	table[0] = infinity()
	for i := 1; i < 16; i++ {
		table[i] = table[i-1].add(g)
	}
	for i, p := range table {
		if lookup(&table, uint64(i)) != p {
			t.Fatalf("slot %d", i)
		}
		if p.double() != p.add(p) {
			t.Fatalf("double %d", i)
		}
	}

	for _, p := range []point{g, g.neg(), infinity(), table[11]} {
		for _, k := range []scalar{{}, {1}, {15}, {16}, {8: 128}, {8: 256}, order(), scalar{1}.neg()} {
			if got := p.mul(k); got == (point{}) || !got.equal(p.mulBits(k)) {
				t.Fatalf("window mismatch for %x", k)
			}
		}
	}
}

func BenchmarkBits(b *testing.B) {
	p, k := basePoint(), scalar{7, 8: 256}
	for b.Loop() {
		p.mulBits(k).affine()
	}
}

func BenchmarkWindow(b *testing.B) {
	p, k := basePoint(), scalar{7, 8: 256}
	for b.Loop() {
		p.mul(k).affine()
	}
}
