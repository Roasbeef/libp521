package curve

import (
	"encoding/hex"
	"math/rand/v2"
	"os"
	"strings"
	"testing"
)

// TestTangentChain compares repeated windows with the original complete
// formulas. The all-zero triple would pass both cross products.
func TestTangentChain(t *testing.T) {
	rng := rand.New(rand.NewPCG(164, 521))
	for _, q := range []point{basePoint(), infinity(), basePoint().neg()} {
		for i := 0; i < 2048; i++ {
			var scale field
			for j := range 8 {
				scale[j] = rng.Uint64()
			}
			scale[8] = rng.Uint64() & topMask
			if scale == (field{}) || scale == prime() {
				t.Fatal("invalid test scale")
			}

			p := point{q.x.mul(scale), q.y.mul(scale), q.z.mul(scale)}
			r := p.fourDoubles()
			want := p.double().double().double().double()
			if r == (point{}) || !r.equal(want) {
				t.Fatalf("bad four doubles at %d", i)
			}
			q = r
		}
	}
}

// TestTangentLean checks the exact triples from lean/TangentVectors.lean.
// In particular, a zero Z must produce the canonical identity (0, 1, 0).
func TestTangentLean(t *testing.T) {
	data, err := os.ReadFile("../../testdata/tangent.txt")
	if err != nil {
		t.Fatal(err)
	}

	read := func(s string) field {
		t.Helper()
		buf, err := hex.DecodeString(s)
		if err != nil || len(buf) != 66 {
			t.Fatalf("invalid fixture %q", s)
		}
		v, ok := decode([66]byte(buf))
		if !ok {
			t.Fatalf("invalid coordinate %q", s)
		}
		return v
	}

	lines := strings.Split(strings.TrimSpace(string(data)), "\n")
	if len(lines) != 22 {
		t.Fatalf("got %d vectors, want 22", len(lines))
	}

	for i, line := range lines {
		parts := strings.Fields(line)
		if len(parts) != 6 {
			t.Fatalf("bad vector %d", i)
		}

		k, z := scalar(read(parts[1])), read(parts[2])
		want := point{read(parts[3]), read(parts[4]), read(parts[5])}
		var got point
		switch parts[0] {
		case "double":
			p := point{y: z}
			if k != (scalar{}) {
				x, y := mulBase(k).affine()
				p = point{x.mul(z), y.mul(z), z}
			}
			got = p.fourDoubles()

		case "challenge":
			got = basePoint().mulChallenge(k)

		default:
			t.Fatalf("unknown operation %q", parts[0])
		}

		if got != want {
			t.Fatalf("vector %d (%s): got %x, want %x", i, parts[0], got, want)
		}
	}
}
