//go:build stdlib

package curve

import (
	"crypto/elliptic"
	"math/rand/v2"
	"testing"
)

// TestStandardLibrary compares affine outputs without importing crypto/elliptic
// into the default test binary.
func TestStandardLibrary(t *testing.T) {
	c := elliptic.P521()
	g := basePoint()
	rng := rand.New(rand.NewPCG(521, 32))
	var n [66]byte
	c.Params().N.FillBytes(n[:])
	if n != order().bytes() {
		t.Fatal("order mismatch")
	}
	for i := 0; i < 32; i++ {
		var k, l [66]byte
		for j := range k {
			k[j], l[j] = byte(rng.Uint64()), byte(rng.Uint64())
		}
		k[0] &= 1
		l[0] &= 1
		a, ok := parseScalar(k)
		b, valid := parseScalar(l)
		if !ok || !valid {
			t.Fatal("invalid fixture")
		}
		var wide [wideSize]byte
		copy(wide[:32], l[1:33])
		copy(wide[32:], k[:])
		// ScalarBaseMult also reduces long scalars modulo the group order.
		wx, wy := c.ScalarBaseMult(wide[:])
		got, ok := g.mul(reduceWide(wide)).compressed()
		if !ok || got != [67]byte(elliptic.MarshalCompressed(c, wx, wy)) {
			t.Fatalf("wide reduction %d", i)
		}
		x, y := c.ScalarBaseMult(k[:])
		u, v := c.ScalarBaseMult(l[:])
		p, q := g.mul(a), g.mul(b)
		check := func(got point, expected []byte) {
			buf, ok := got.compressed()
			if !ok || buf != [67]byte(expected) {
				t.Fatalf("case %d: %x != %x", i, buf, expected)
			}
		}
		check(p, elliptic.MarshalCompressed(c, x, y))
		check(mulBase(a), elliptic.MarshalCompressed(c, x, y))
		xx, yy := c.Add(x, y, u, v)
		check(p.add(q), elliptic.MarshalCompressed(c, xx, yy))
		check(g.mul(a.add(b)), elliptic.MarshalCompressed(c, xx, yy))
		xx, yy = c.Double(x, y)
		check(p.add(p), elliptic.MarshalCompressed(c, xx, yy))
		xx, yy = c.ScalarMult(x, y, l[:])
		check(p.mul(b), elliptic.MarshalCompressed(c, xx, yy))
		check(g.mul(a.mul(b)), elliptic.MarshalCompressed(c, xx, yy))
	}
}

func BenchmarkAffine(b *testing.B) {
	var buf [66]byte
	rng := rand.New(rand.NewPCG(521, 32))
	for i := range buf {
		buf[i] = byte(rng.Uint64())
	}
	buf[0] = 1
	buf[1] &= 127
	k, _ := parseScalar(buf)
	g := basePoint()
	p := g.mul(k)
	x, y := p.affine()
	p = point{x, y, field{1}}
	b.Run("Add", func(b *testing.B) {
		for b.Loop() {
			g.add(p).affine()
		}
	})
	b.Run("Double", func(b *testing.B) {
		for b.Loop() {
			p.double().affine()
		}
	})
	b.Run("ScalarBaseMult", func(b *testing.B) {
		for b.Loop() {
			mulBase(k).affine()
		}
	})
	b.Run("ScalarMult", func(b *testing.B) {
		for b.Loop() {
			p.mul(k).affine()
		}
	})
}
