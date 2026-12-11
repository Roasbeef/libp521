// Package bench measures the standard library's affine P-521 interface.
package bench

import (
	"crypto/elliptic"
	"math/rand/v2"
	"testing"
)

// scalar returns a reproducible 521-bit scalar below the group order.
func scalar() (k [66]byte) {
	r := rand.New(rand.NewPCG(521, 32))
	for i := range k {
		k[i] = byte(r.Uint64())
	}
	k[0] = 1
	k[1] &= 127
	return k
}

func BenchmarkP521(b *testing.B) {
	curve := elliptic.P521()
	gx, gy := curve.Params().Gx, curve.Params().Gy
	k := scalar()
	x, y := curve.ScalarBaseMult(k[:])
	b.Run("IsOnCurve", func(b *testing.B) {
		for b.Loop() {
			if !curve.IsOnCurve(gx, gy) {
				b.Fatal("invalid generator")
			}
		}
	})
	b.Run("Add", func(b *testing.B) {
		for b.Loop() {
			curve.Add(gx, gy, x, y)
		}
	})
	b.Run("Double", func(b *testing.B) {
		for b.Loop() {
			curve.Double(x, y)
		}
	})
	b.Run("ScalarBaseMult", func(b *testing.B) {
		for b.Loop() {
			curve.ScalarBaseMult(k[:])
		}
	})
	b.Run("ScalarMult", func(b *testing.B) {
		for b.Loop() {
			curve.ScalarMult(x, y, k[:])
		}
	})
}
