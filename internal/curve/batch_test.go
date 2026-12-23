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

// TestBatchCoefficientDomain distinguishes the fixed first coefficient
// from the 128-bit draws that follow it in deterministic verification.
func TestBatchCoefficientDomain(t *testing.T) {
	// With R = P = G and e = 1, the correct response is 2.
	row := Equation{
		key: basePoint(), nonce: basePoint(),
		response: scalar{2}, challenge: scalar{1},
	}
	rows := []Equation{row, row}
	weights := [][66]byte{{65: 1}, {}}
	if !CheckBatchNonConst(rows, weights) {
		t.Fatal("rejected a zero trailing coefficient")
	}
	weights[0] = [66]byte{}
	if CheckBatchNonConst(rows, weights) {
		t.Fatal("accepted a zero first coefficient")
	}
}
