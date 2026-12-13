package curve

import (
	"encoding/hex"
	"math/rand/v2"
	"testing"
)

// refAdd works from right to left in base 256. It folds an excess
// bit back into byte 65 and handles p separately.
func refAdd(x, y [66]byte) [66]byte {
	carry := 0
	for i := 65; i >= 0; i-- {
		s := int(x[i]) + int(y[i]) + carry
		x[i], carry = byte(s), s>>8
	}
	if x[0] >= 2 {
		x[0] -= 2
		for i := 65; i >= 0; i-- {
			x[i]++
			if x[i] != 0 {
				break
			}
		}
	}
	if x[0] == 1 {
		for _, b := range x[1:] {
			if b != 255 {
				return x
			}
		}
		return [66]byte{}
	}
	return x
}

// refMul scans the multiplier one bit at a time.
func refMul(x, y [66]byte) (z [66]byte) {
	for _, b := range y {
		for j := 7; j >= 0; j-- {
			z = refAdd(z, z)
			if b>>j&1 != 0 {
				z = refAdd(z, x)
			}
		}
	}
	return z
}

func TestField(t *testing.T) {
	p := prime()
	max := p
	max[0]--
	if _, ok := decode(p.bytes()); ok {
		t.Fatal("accepted p")
	}
	for i := 1; i < 8; i++ {
		if _, ok := decode([66]byte{1 << i}); ok {
			t.Fatalf("accepted bit %d", 520+i)
		}
	}
	cases := []field{{}, {1}, {2}, max, {8: 256}, {0: ^uint64(0)}, {8: topMask}}
	for i := 0; i < 8; i++ {
		var v field
		v[i] = 1 << 63
		cases = append(cases, v)
	}
	check := func(x, y field) {
		a, b := x.bytes(), y.bytes()
		if got, ok := decode(a); !ok || got != x {
			t.Fatalf("round trip %x", a)
		}
		if got := x.add(y); got[8] > topMask || got.bytes() != refAdd(a, b) {
			t.Fatalf("add %x %x", a, b)
		}
		if got := x.sub(y); got[8] > topMask || got == p || refAdd(got.bytes(), b) != a {
			t.Fatalf("sub %x %x", a, b)
		}
		if got := x.mul(y); got[8] > topMask || got.bytes() != refMul(a, b) {
			t.Fatalf("mul %x %x", a, b)
		}
		if x.square() != x.mul(x) {
			t.Fatalf("square %x", a)
		}
		want := field{1}
		if x == (field{}) {
			want = field{}
		}
		inv := x.inverse()
		if inv[8] > topMask || inv == p || refMul(a, inv.bytes()) != want.bytes() || x == (field{}) && inv != x {
			t.Fatalf("inverse %x", a)
		}
	}
	for _, x := range cases {
		for _, y := range cases {
			check(x, y)
		}
	}
	r := rand.New(rand.NewPCG(1, 521))
	sample := func() (x field) {
		for i := range x {
			x[i] = r.Uint64()
		}
		x[8] &= topMask
		return x
	}
	for i := 0; i < 1024; i++ {
		check(sample(), sample())
	}
}

// TestSquares compares the paired loop and its odd tail with one square at a time.
func TestSquares(t *testing.T) {
	x, _, _ := generator(t)
	for _, n := range []int{-3, -2, -1, 0, 1, 2, 3, 4, 256, 519} {
		want := x
		for i := 0; i < n; i++ {
			want = want.square()
		}
		if x.squares(n) != want {
			t.Fatalf("squares(%d) mismatch", n)
		}
	}
}

func BenchmarkMul(b *testing.B) {
	x := field{7, 8: 1}
	for b.Loop() {
		x = x.mul(x)
	}
}

func BenchmarkSquare(b *testing.B) {
	x := field{7, 8: 1}
	for b.Loop() {
		x = x.square()
	}
}

func BenchmarkInverse(b *testing.B) {
	x := field{7, 8: 1}
	for b.Loop() {
		x = x.inverse()
	}
}

// generator returns the coordinates and b from SEC 2, section 2.6.1.
func generator(t testing.TB) (field, field, field) {
	parse := func(s string) field {
		t.Helper()
		buf, err := hex.DecodeString(s)
		if err != nil || len(buf) != 66 {
			t.Fatalf("bad vector %q", s)
		}
		x, ok := decode([66]byte(buf))
		if !ok {
			t.Fatalf("noncanonical vector %q", s)
		}
		return x
	}
	x := parse("00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d" +
		"3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66")
	y := parse("011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e" +
		"662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650")
	b := parse("0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef1" +
		"09e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00")
	return x, y, b
}

func TestGenerator(t *testing.T) {
	x, y, b := generator(t)
	if y.square() != x.square().sub(field{3}).mul(x).add(b) {
		t.Fatal("generator is off curve")
	}
}

// BenchmarkGeneratorEquation starts with decoded field elements.
func BenchmarkGeneratorEquation(b *testing.B) {
	x, y, coef := generator(b)
	for b.Loop() {
		if y.square() != x.square().sub(field{3}).mul(x).add(coef) {
			b.Fatal("invalid generator")
		}
	}
}
