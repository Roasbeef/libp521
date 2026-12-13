package curve

import (
	"math/rand/v2"
	"testing"
)

// mulBits is the original double-and-add scalar product.
func (a scalar) mulBits(b scalar) (z scalar) {
	for i := 520; i >= 0; i-- {
		z = z.add(z)
		z = z.choose(z.add(a), b.bit(i))
	}

	return z
}

// reduceBits consumes 784 bits in big-endian order. After each bit the
// accumulator is the residue of the prefix processed so far.
func reduceBits(buf [wideSize]byte) (z scalar) {
	for i := 0; i < wideSize; i++ {
		for j := 7; j >= 0; j-- {
			z = z.add(z).add(scalar{uint64(buf[i] >> uint(j) & 1)})
		}
	}

	return z
}

func TestMontConstants(t *testing.T) {
	if nInv*order()[0] != ^uint64(0) {
		t.Fatal("nInv*n differs from -1 modulo 2^64")
	}

	// Derive both residues using only scalar addition.
	x := scalar{1}
	for i := 1; i <= 1152; i++ {
		x = x.add(x)
		if i == 1088 && x != power1088() || i == 1152 && x != power1152() {
			t.Fatalf("incorrect residue for 2^%d", i)
		}
	}
}

func TestMontProduct(t *testing.T) {
	check := func(a, b scalar) {
		t.Helper()
		want := a.mulBits(b)
		if got := a.mul(b); got != want {
			t.Fatalf("mul(%x, %x) = %x, want %x", a, b, got, want)
		}

		// Undo the division by R after multiplying the inputs
		// directly, so we also exercise the raw kernel.
		if got := mont(mont(a, b), power1152()); got != want {
			t.Fatalf("mont(%x, %x)*R = %x, want %x", a, b, got, want)
		}
	}

	max, _ := order().minus(scalar{1})
	cases := []scalar{{}, {1}, {2}, max, {8: 511}, power1088(), power1152()}
	for i := 0; i < 9; i++ {
		var x scalar
		x[i] = 1
		prev, _ := x.minus(scalar{1})
		cases = append(cases, x, prev)
	}
	for _, a := range cases {
		for _, b := range cases {
			check(a, b)
		}
	}

	r := rand.New(rand.NewPCG(17, 31))
	random := func() (x scalar) {
		for i := range x {
			x[i] = r.Uint64()
		}
		x[8] &= 511

		return x.add(scalar{})
	}
	for i := 0; i < 16384; i++ {
		check(random(), random())
	}
}

func TestWideReduction(t *testing.T) {
	check := func(buf [wideSize]byte) {
		t.Helper()
		if got, want := reduceWide(buf), reduceBits(buf); got != want {
			t.Fatalf("reduceWide(%x) = %x, want %x", buf, got, want)
		}
	}

	// Exercise every input bit in isolation, including both sides
	// of the split between the high and low parts.
	for i := 0; i < 8*wideSize; i++ {
		var buf [wideSize]byte
		buf[i/8] = 1 << uint(i%8)
		check(buf)
	}

	var buf [wideSize]byte
	check(buf)
	for i := range buf {
		buf[i] = 255
	}
	check(buf)

	r := rand.New(rand.NewPCG(43, 59))
	for i := 0; i < 16384; i++ {
		for j := range buf {
			buf[j] = byte(r.Uint64())
		}
		check(buf)
	}
}

func BenchmarkScalar(b *testing.B) {
	s := ShakeProfile()
	d := s.hashScalar("study/private", []byte("key"))
	w := s.hashScalar("study/challenge", []byte("challenge"))
	msg := []byte("example")
	buf := [98]byte(s.Expand(98, "study/wide", msg))
	k := d.bytes()
	_, pk := evenKey(d)
	aux := [32]byte{1}
	sig, ok := s.Sign(k, msg, aux)
	if !ok {
		b.Fatal("sign")
	}
	b.Run("mul", func(b *testing.B) {
		for b.Loop() {
			d.mul(w)
		}
	})
	b.Run("wide", func(b *testing.B) {
		for b.Loop() {
			reduceWide(buf)
		}
	})
	b.Run("partial", func(b *testing.B) {
		t := round{b: w, e: d, odd: 1}
		for b.Loop() {
			partial(w, d, d, w, t)
		}
	})
	b.Run("Sign", func(b *testing.B) {
		for b.Loop() {
			if _, ok := s.Sign(k, msg, aux); !ok {
				b.Fatal("sign")
			}
		}
	})
	b.Run("Verify", func(b *testing.B) {
		for b.Loop() {
			if !s.Verify(pk, msg, sig) {
				b.Fatal("verify")
			}
		}
	})
}
