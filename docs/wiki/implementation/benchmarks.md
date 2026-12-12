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
(cd bench && go test -run '^$' -bench . -benchmem -count=5 -benchtime=300ms .)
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
each case. The original loop used a full addition for every doubling and
a second addition for each bit. It had no precomputed base table.

Replay the [five samples](../../raw/affine-m4-max.txt) with
`go test -tags stdlib -run '^$' -bench Affine -benchmem -count=5 -benchtime=300ms ./internal/curve`.
Run `go test -tags stdlib ./...` to include the oracle checks. The tag
keeps the standard library curve out of the default test binary.

## Three-curve comparison before optimization

Our target is a lower median than Go P-521 on **each** row using the
same scalar, decoded affine inputs and affine outputs. Track allocations
as well as latency. A win on one row says nothing about the other three.

Run [compare.sh](../../../bench/compare.sh) from the repository root.
It builds both test binaries once, then alternates them for five rounds
of 300 ms samples. The [bench module](../../../bench/go.mod) pins
btcec/v2 v2.5.1 and requires Go 1.26.10. The library remains on Go 1.24.
We use btcec's S256 affine interface with a separate full-width 256-bit
scalar and P = kG. The curve and scalar width differ, so those timings
provide context for Bitcoin applications. They do not establish equal
security properties or comparable timing behavior.

| Operation | libp521 ns/op | Go P-521 ns/op | btcec secp256k1 ns/op |
|---|---:|---:|---:|
| G + P | 66,727 | 57,233 | 13,084 |
| 2P | 73,523 | 57,805 | 13,311 |
| kG | 3,039,297 | 396,540 | 33,357 |
| kP | 3,099,854 | 1,147,006 | 117,466 |

The [raw samples](../../raw/three-curves-m4-max.txt) show substantial
host variation. For example, Go's fixed-base samples span 212 to 441 µs.
Repeat close comparisons on an idle host before drawing conclusions.

## Expanding the field loops

The [paired run](../../raw/field-generated-m4-max.txt) compares the
[generated code](field.md) and its loop references in one test binary.
Both start at the same field element and feed each result into the next
iteration. Five samples gave the following medians on the M4 Max.

| Operation | Loop ns/op | Generated ns/op |
|---|---:|---:|
| Multiply | 125.3 | 109.8 |
| Square | 153.1 | 103.9 |

Both versions reported zero allocations. The multiply ranges overlap,
so repeat that comparison before relying on its margin. Run
`go test -run '^$' -bench 'Benchmark(Mul|Square)' -count=5 -benchtime=300ms -benchmem ./internal/curve`.

## Variable-base window

The [window comparison](../../raw/window-m4-max.txt) holds field
arithmetic fixed. Each iteration includes table construction for the
window method and affine conversion for both methods. Both use the
generator as a variable input and k = 2⁵²⁰ + 7. The sparse scalar
exercises the identity digit on most iterations. The separate three-curve
benchmark uses a dense scalar.

The median fell from 1,671,623 to 995,398 ns/op over five samples with
zero allocations. Replay with
`go test -run '^$' -bench '^Benchmark(Bits|Window)$' -benchmem -count=5 -benchtime=300ms ./internal/curve`.

## After generated field arithmetic and the four-bit window

[Five interleaved rounds](../../raw/window-comparison-m4-max.txt)
at `0de7c49` used the same comparison script as the baseline.

| Operation | libp521 ns/op | Go P-521 ns/op | btcec secp256k1 ns/op |
|---|---:|---:|---:|
| G + P | 37,331 | 54,022 | 13,945 |
| 2P | 45,751 | 55,535 | 13,309 |
| kG | 1,186,969 | 317,535 | 31,715 |
| kP | 1,215,638 | 972,465 | 97,341 |

Addition and doubling had lower medians in this run. The ranges overlap
substantially. Both scalar multiplications remain slower. Fixed-base
multiplication has the largest gap, since that revision rebuilt the same
table for G on every call. The two multiplication rows exercised the same
algorithm with different input points.

## Signed five-bit generator table

The [fixed-base run](../../raw/fixed-base-m4-max.txt) separates the cost
of building the table from the cost of using it. We measured construction
with `go test -run '^$' -bench '^BenchmarkBuildRows$' -benchtime=300ms -count=5 -benchmem ./internal/curve`
before running `./bench/compare.sh`. The table occupies 362,880 bytes
before allocator rounding. It took a median of 4.28 ms to build, with
one allocation of about 360 KiB. Importing the package incurs this cost
even when a program only parses a key.

| Operation | libp521 ns/op | Go P-521 ns/op | btcec secp256k1 ns/op |
|---|---:|---:|---:|
| G + P | 63,027 | 66,642 | 20,565 |
| 2P | 63,060 | 62,338 | 19,057 |
| kG | 381,492 | 417,590 | 46,466 |
| kP | 1,622,050 | 1,507,435 | 163,727 |

With the table ready, kG took about 9% less time than Go P-521 in
this run. All four local operations reported zero timed allocations.
Doubling and variable-base multiplication still missed the target.
Absolute times differ across runs, so compare within the same run.

## Affine comparison at 9625650

We ran `./bench/compare.sh` after the Lean builds finished on the
Apple M4 Max with Go 1.27.3, darwin/arm64. Each entry is the median
of [five interleaved samples](../../raw/affine-9625650-m4-max.txt).
The generator table was already initialized.

| Operation | libp521 ns/op | Go P-521 ns/op | btcec secp256k1 ns/op |
|---|---:|---:|---:|
| G + P | 27,882 | 28,241 | 7,751 |
| 2P | 27,514 | 27,303 | 7,665 |
| kG | 162,602 | 181,339 | 19,731 |
| kP | 706,586 | 628,899 | 70,148 |

All four libp521 operations reported zero timed allocations.
Fixed-base multiplication took 10.3% less time than Go P-521.
Variable-base multiplication took 12.4% more and remains the largest
gap. Addition and doubling were within 1.3% of Go P-521. The sample
ranges overlap for addition. Compare implementations within this run
since host load varies across runs.
