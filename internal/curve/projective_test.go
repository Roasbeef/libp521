package curve

import (
	"crypto/sha256"
	"encoding/hex"
	"math/rand/v2"
	"testing"
)

// TestProjectiveProducts pins all three coordinates from the value-based
// formulas. Affine comparison alone would miss a change in projective scale.
func TestProjectiveProducts(t *testing.T) {
	rng := rand.New(rand.NewPCG(521, 32))
	fixed, variable := sha256.New(), sha256.New()
	p := basePoint()
	// Check all nine words before serializing the short top limb.
	coordinate := func(x field) [66]byte {
		t.Helper()
		if x[8] > topMask || x == prime() {
			t.Fatalf("noncanonical coordinate %x", x)
		}

		return x.bytes()
	}

	for i := 0; i < 256; i++ {
		var buf [66]byte
		for j := range buf {
			buf[j] = byte(rng.Uint64())
		}
		buf[0] = 1
		buf[1] &= 127
		k, ok := parseScalar(buf)
		if !ok {
			t.Fatal("invalid fixture")
		}
		q, r := mulBase(k), p.mul(k)
		for _, x := range []field{q.x, q.y, q.z} {
			b := coordinate(x)
			fixed.Write(b[:])
		}
		for _, x := range []field{r.x, r.y, r.z} {
			b := coordinate(x)
			variable.Write(b[:])
		}
		p = q
	}
	const wantFixed = "d802e24e606278051b3e13dc11079584ac7a498d26f521fa72f22bdf622135f2"
	const wantVariable = "eda85fa4ecb514b76e0138e7b6d41039dcfe1747cbaf790d4132e477b436d644"
	if got := hex.EncodeToString(fixed.Sum(nil)); got != wantFixed {
		t.Errorf("fixed-base digest %s", got)
	}
	if got := hex.EncodeToString(variable.Sum(nil)); got != wantVariable {
		t.Errorf("variable-base digest %s", got)
	}
}
