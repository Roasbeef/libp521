---
title: P-521 benchmarks
type: implementation
updated: 2026-12-11
sources: [docs/raw/field-m4-max.txt, docs/raw/equation-m4-max.txt, docs/raw/stdlib-m4-max.txt]
---

# P-521 benchmarks

We ran Go 1.27.3 on an Apple M4 Max, darwin/arm64. Each row reports the
median of five 300 ms samples. Setup runs outside the timed loop.

| Operation | ns/op | allocs/op |
|---|---:|---:|
| Field multiplication | 84.55 | 0 |
| Field square | 84.28 | 0 |
| Field inverse | 45,107 | 0 |
| Generator equation on decoded limbs | 278.6 | 0 |
| Go P521().IsOnCurve(G) | 656 | 5 |
| Go P521().Add(G, P) | 29,297 | 15 |
| Go P521().Double(P) | 28,642 | 10 |
| Go P521().ScalarBaseMult(k) | 188,984 | 9 |
| Go P521().ScalarMult(P, k) | 659,164 | 10 |

The [field measurements](../../raw/field-m4-max.txt) overlap for
multiplication and squaring. On this machine inversion costs about 534
multiplications. That ratio motivates keeping points in projective
coordinates across a sequence of operations.

The [generator check](../../raw/equation-m4-max.txt) starts with
canonical limbs and evaluates y² = (x² - 3)x + b. Go's
[IsOnCurve](https://pkg.go.dev/crypto/elliptic#Curve) accepts arbitrary
integer coordinates. The two checks use the same G, but only the latter
includes the cost of validating and converting the inputs. These timings
can't tell us which field multiplier is faster.

The [standard library runs](../../raw/stdlib-m4-max.txt) use a fixed
521-bit k and P = kG. Each point operation uses the affine interface.
A future comparison needs to include conversion back to affine coordinates
on both sides. See the [benchmark inputs](../../../bench/stdlib_test.go).

## Replay

```sh
go test -run '^$' -bench . -benchmem -count=5 -benchtime=300ms ./internal/curve
go test -run '^$' -bench . -benchmem -count=5 -benchtime=300ms bench/stdlib_test.go
```

[Field arithmetic](field.md) · [Overview](../overview.md)

The [bench module](../../../bench/go.mod) isolates the standard library
curve's `big.Int` interface. Running `go test ./...` in the root covers
the fixed-limb code. Run `(cd bench && go test -bench . -benchmem ./...)`
to exercise the Go curve separately.

## First affine comparison

The [Go differential tests](../../../internal/curve/stdlib_test.go) use 32 deterministic
scalar pairs. The benchmarks use the same k and P as the standard library
runs above. Each timed iteration starts with decoded coordinates and
returns affine coordinates, including the projective inversion in libp521.
The Go interface also converts the integers at its API boundary.

| Operation | libp521 median ns/op | Go P521 median ns/op |
|---|---:|---:|
| G + P | 46,364 | 29,297 |
| 2P | 46,377 | 28,642 |
| kG | 1,760,966 | 188,984 |
| kP | 1,761,550 | 659,164 |

All four libp521 operations reported zero allocations. Go was faster in
each case. The current loop uses a full addition for every doubling and
a second addition for each bit. It has no precomputed base table.

Replay the [five samples](../../raw/affine-m4-max.txt) with
`go test -tags stdlib -run '^$' -bench Affine -benchmem -count=5 -benchtime=300ms ./internal/curve`.
Run `go test -tags stdlib ./...` to include the oracle checks. The tag
keeps the standard library curve out of the default test binary.
