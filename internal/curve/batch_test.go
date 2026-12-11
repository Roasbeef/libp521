package curve

import "testing"

// TestMultiScalar checks the bucket sum against the separate fixed-window
// multiplications, including cancellation within a bucket and bit 520.
func TestMultiScalar(t *testing.T) {
	g := basePoint()
	max, _ := order().minus(scalar{1})
	terms := []term{
		{g, scalar{}},
		{g, max},
		{g.neg(), max},
		{g.double(), scalar{8: 1 << 8}},
		{g, scalar{0: 15, 1: 1, 7: 15 << 60}},
	}

	want := infinity()
	for i, v := range terms {
		want = want.add(v.p.mul(v.k))
		got := multiScalarNonConst(terms[:i+1])
		if !got.equal(want) {
			t.Fatalf("wrong bucket sum for %d terms", i+1)
		}
	}
}
