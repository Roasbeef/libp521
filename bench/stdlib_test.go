// Package bench compares affine operations on P-521 and secp256k1.
package bench

import (
	"crypto/elliptic"
	"math/rand/v2"
	"testing"

	"github.com/btcsuite/btcd/btcec/v2"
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
	k := scalar()
	benchmarkAffine(b, elliptic.P521(), k[:])
}

// BenchmarkSecp256k1 uses a full-width 256-bit scalar. The leading bits
// 10 keep the input below the group order without taking a reduction.
func BenchmarkSecp256k1(b *testing.B) {
	buf := scalar()
	k := buf[len(buf)-32:]
	k[0] = k[0]&0x3f | 0x80
	benchmarkAffine(b, btcec.S256(), k)
}

// benchmarkAffine starts with decoded points and times affine outputs.
// Computing P before the timer also warms the fixed-base tables.
func benchmarkAffine(b *testing.B, curve elliptic.Curve, k []byte) {

	gx, gy := curve.Params().Gx, curve.Params().Gy
	x, y := curve.ScalarBaseMult(k)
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
			curve.ScalarBaseMult(k)
		}
	})
	b.Run("ScalarMult", func(b *testing.B) {
		for b.Loop() {
			curve.ScalarMult(x, y, k)
		}
	})
}
