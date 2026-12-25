---
title: P-521 benchmarks
type: implementation
updated: 2026-12-24
sources: [docs/raw/challenge-base-m4-max.txt, docs/raw/challenge-tangent-m4-max.txt, docs/raw/field-m4-max.txt, docs/raw/equation-m4-max.txt, docs/raw/stdlib-m4-max.txt, docs/raw/point-m4-max.txt, docs/raw/point-paired-m4-max.txt, docs/raw/squares-base-m4-max.txt, docs/raw/squares-paired-m4-max.txt, docs/raw/scalar-base-m4-max.txt, docs/raw/scalar-mont-m4-max.txt, docs/raw/integrated-m4-max.txt, docs/raw/draw-v3-m4-max.txt, docs/raw/draw-v4-m4-max.txt]
---

# P-521 benchmarks

We ran Go 1.27.3 on an Apple M4 Max, darwin/arm64. Unless noted, each row
reports the median of five 300 ms samples. Setup runs outside the timed loop.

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
Variable-base multiplication took 12.4% more in that run. Addition and doubling were within 1.3% of Go P-521. The sample
ranges overlap for addition. Compare implementations within this run
since host load varies across runs.

## Reusing field elements in point operations

We kept four-bit windows for kP and signed five-bit windows for kG.
We retained table selection and the projective formulas and
changed how [point arithmetic](points.md#reusing-a-field-element)
passes field elements between operations. Three runs of
`./bench/compare.sh` gave [15 samples per operation](../../raw/point-m4-max.txt).
Each run interleaves the two binaries five times. Other builds were
running on this M4 Max. Compare the implementations within this run.

| Operation | libp521 ns/op | Go P-521 ns/op | Time saved vs Go P-521 | btcec secp256k1 ns/op |
|---|---:|---:|---:|---:|
| G + P | 26,515 | 30,140 | 12.03% | 8,751 |
| 2P | 26,489 | 29,403 | 9.91% | 8,602 |
| kG | 124,208 | 196,768 | 36.88% | 21,949 |
| kP | 500,764 | 683,078 | 26.69% | 77,824 |

Each number is a median. The P-521 inputs use the same 521-bit
scalar. The btcec run uses 256 bits. The libp521 code starts with
decoded fields and returns affine field elements. Both reference
APIs use big integers. All four libp521 measurements reported zero
allocations. The fixed-base table was warm before timing.

We matched the P-521 benchmark names for `benchstat`. It reported
$p<0.001$ for each operation. To reproduce the comparison from
the repository root, keep only the two P-521 implementations.

```sh
samples=docs/raw/point-m4-max.txt
dir=$(mktemp -d)
sed -n 's/^BenchmarkP521\//BenchmarkPoint\//p' "$samples" > "$dir/go.txt"
sed -n 's/^BenchmarkAffine\//BenchmarkPoint\//p' "$samples" > "$dir/lib.txt"
benchstat "$dir/go.txt" "$dir/lib.txt"
```

### Sample ranges and setup

The intervals below show the minimum and maximum in µs. The last
column lists allocations per operation for libp521, Go P-521 and
btcec in that order. These counts held across all 15 samples.

| Operation | libp521 | Go P-521 | btcec | Allocations |
|---|---:|---:|---:|---:|
| G + P | 25.32–28.23 | 29.13–34.85 | 8.49–9.34 | 0 / 15 / 12 |
| 2P | 24.99–30.27 | 28.30–32.77 | 8.36–9.52 | 0 / 10 / 8 |
| kG | 115.47–139.21 | 189.09–238.36 | 20.77–23.48 | 0 / 9 / 4 |
| kP | 476.14–532.57 | 646.62–793.47 | 73.09–85.06 | 0 / 10 / 8 |

The generator table has 105 rows of 16 points, each with three
nine-word coordinates. It holds 362,880 bytes before rounding.
A package initialization trace recorded one 368,640-byte allocation
and 1.2 ms of elapsed time. The median of 15 separate builds of
the table was 1.148 ms, ranging from 1.144 to 1.152 ms. The
[raw measurements](../../raw/point-m4-max.txt) include both checks.

```sh
go test -run '^$' -bench '^BenchmarkBuildRows$' -count=15 -benchmem -benchtime=300ms ./internal/curve
go test -c -o "$dir/curve.test" ./internal/curve
GODEBUG=inittrace=1 "$dir/curve.test" -test.run '^$' 2>&1 | grep 'libp521/internal/curve '
```

The results characterize this host. A run on amd64 and a timing
analysis on the target compiler remain separate checks.

## Paired squaring

When we convert a projective point back to affine coordinates, we
invert Z. Most of that inversion consists of repeated squaring.
[`field.squares`](../../../internal/curve/field.go) alternates between
two field elements, leaving every second result in the original
slot. This avoids copying nine words after every square. A final
single square handles odd counts such as the 519 used to lift an x
coordinate. The [proof](../verification/overview.md) tracks both
locations and the remaining count.

### Isolating the loop change

We compared the [one-step loop](../../raw/squares-base-m4-max.txt)
at `37fc371` with the [paired loop](../../raw/squares-paired-m4-max.txt)
on Go 1.27.3, darwin/arm64, Apple M4 Max. Each binary ran 12 times
with 400 ms per sample and `-cpu=1`. We ran the first binary, the
second twice and the first again, repeating this order six times.

| Operation | One step | Paired | Time saved |
|---|---:|---:|---:|
| Inversion | 24.37 µs | 21.99 µs | 9.74% |
| G + P | 25.28 µs | 22.89 µs | 9.45% |
| 2P | 25.22 µs | 22.89 µs | 9.27% |
| kG | 115.9 µs | 113.5 µs | 2.07% |
| kP | 474.6 µs | 469.7 µs | 1.03% |

All five operations reported zero allocations. The arm64 stack
frame for `squares` grew from 192 to 256 bytes. In the arm64 and
amd64 Go compiler listings the conditional branches in `squares`
test stack space and the public count. This inspection doesn't
establish constant-time execution.

```sh
go test -tags stdlib -run '^$' -bench '^(BenchmarkInverse|BenchmarkAffine)$' -benchmem -benchtime=400ms -cpu=1 ./internal/curve
benchstat docs/raw/squares-base-m4-max.txt docs/raw/squares-paired-m4-max.txt
```

### Comparing with Go and btcec

We ran `./bench/compare.sh` three times on the paired version.
These [15 interleaved samples](../../raw/point-paired-m4-max.txt)
per operation use the same host, toolchain and affine interfaces
as the preceding comparison. The samples below include the range
in parentheses. Compare columns within this run. The loop comparison
above isolates the contribution of paired squaring.

| Operation | libp521 µs | Go P-521 µs | Time saved vs Go | btcec µs |
|---|---:|---:|---:|---:|
| G + P | 22.81 (22.72–25.67) | 28.97 (28.84–34.04) | 21.25% | 8.47 (8.42–10.47) |
| 2P | 22.76 (22.64–25.15) | 28.18 (28.06–32.58) | 19.23% | 8.34 (8.31–8.93) |
| kG | 112.97 (112.36–133.05) | 187.83 (185.83–228.83) | 39.85% | 20.77 (20.66–27.43) |
| kP | 468.73 (467.18–506.68) | 646.52 (642.22–879.33) | 27.50% | 73.04 (72.66–79.38) |

The allocation counts were unchanged in all three columns. For each
P-521 operation, `benchstat` reported $p<0.001$ using the commands
above with `samples=docs/raw/point-paired-m4-max.txt`. The table
builder took a median of 1.139 ms over 15 runs (1.125–1.181 ms).
One initialization trace recorded 1.1 ms and one 368,640-byte
allocation. Timings on amd64 remain open.

## Scalar arithmetic modulo the group order

We replaced the bit loops in `scalar.mul` and `reduceWide` with a
[nine-word Montgomery product](../../../internal/curve/mont.go) using
[Botrel and El Housni, Algorithm 2](https://doi.org/10.46586/tches.v2023.i3.504-521).
A scalar product takes two calls to `mont`. The first multiplies one
input by R = 2^576 modulo n. The second multiplies by the other input
and divides by R. For a 98-byte hash we split off the low 512 bits,
shift the high 272 bits by 512 with one call to `mont`, then add the
two residues. Point operations still use the same coordinate field.

The original scalar product always ran 521 rounds. It reused modular
addition and a masked selection, which made the loop easy to check.
Montgomery multiplication also has fixed loop bounds. The extra proof
work is in the [carry bounds and final subtraction](../verification/overview.md),
including the fact that the two high carries fit in one word.

We inspected the Go 1.27.3 compiler listing for `curve.mont` on
darwin/arm64 and linux/amd64 with `go build -gcflags=-S ./internal/curve`.
The conditional branches check stack space and loop counters. This
observation applies to those builds. The Lean proofs establish the
arithmetic result and make no claim about instruction timing.

On an Apple M4 Max with Go 1.27.3, darwin/arm64, we compared the
[bit loops at ef8fadc](../../raw/scalar-base-m4-max.txt) with the
[Montgomery implementation at 912ab91](../../raw/scalar-mont-m4-max.txt).
We alternated which binary ran first over six pairs of runs with
`-cpu=1`. The table gives medians. We ran other builds during the
comparison, so compare the columns within this run.

| Operation | Bit loops | Montgomery | Time saved |
|---|---:|---:|---:|
| Scalar product | 32,777 ns | 240.3 ns | 99.27% |
| 98-byte reduction | 42,697 ns | 152.9 ns | 99.64% |
| MuSig2 partial signature arithmetic | 98,669 ns | 818.2 ns | 99.17% |
| Internal Schnorr signing | 1.389 ms | 1.226 ms | 11.73% |
| Internal Schnorr verification | 960.3 µs | 926.7 µs | Inconclusive |
| Weighted batch of 32 | 17.20 ms | 13.78 ms | 19.87% |

The partial signature row measures `partial` alone. Signing and batch
verification also spend time on point multiplication. For single
verification, `benchstat` reported p = 0.093. All other rows had
p = 0.002. Allocation counts stayed the same, with zero allocations in
the first three rows.

To repeat the comparison on this branch, use `1a5db03` for the bit
loops and `0e4abc3` for Montgomery. The Go sources and module files
match the two measured revisions, respectively. Copy just
[`BenchmarkScalar`](../../../internal/curve/mont_test.go) and its
`testing` import into a test file in the baseline's `internal/curve`
package. Run each command once per sample in both trees, reversing the
order after each pair. The last command compares the recorded samples.

```sh
go test -run '^$' -bench '^BenchmarkScalar$' -benchmem -benchtime=200ms -cpu=1 ./internal/curve
go test -run '^$' -bench '^BenchmarkBatch$/^weighted$/^32$' -benchmem -benchtime=300ms -cpu=1 ./schnorr
benchstat docs/raw/scalar-base-m4-max.txt docs/raw/scalar-mont-m4-max.txt
```

## Combined scalar and point operations

We reran the [benchmarks](../../raw/integrated-m4-max.txt) with the
Montgomery scalar code and the point changes in the same build. In
each of ten rounds we alternated which binary ran first. Each benchmark
used one CPU and a 150 ms target on the same M4 Max. The Goose replay
ran concurrently, so use these medians as an integration check.

| Operation | libp521 | Go P-521 | btcec secp256k1 |
|---|---:|---:|---:|
| Add | 23.00 µs | 29.14 µs | 8.53 µs |
| Double | 22.67 µs | 28.28 µs | 8.44 µs |
| kG | 113.21 µs | 188.22 µs | 20.77 µs |
| kP | 470.79 µs | 651.33 µs | 72.96 µs |

All four native operations allocated zero bytes in the timed loop.
The same run measured 226.6 ns per scalar product, 150.6 ns per
98-byte reduction, 824 µs to sign, 616 µs to verify and 8.77 ms
to verify a weighted batch of 32 signatures. The native API uses
decoded limbs. The reference APIs use big integers, and btcec uses
a 256-bit scalar.

```sh
benchstat docs/raw/integrated-m4-max.txt
```

## Packed points with 66-byte draws

What does shortening a draw buy us once we keep parity? We compared
[draft 3](https://github.com/Roasbeef/libp521/tree/0bc5e768eda96d2da4974345478c156b64f9ab45)
and [draft 4](https://github.com/Roasbeef/libp521/tree/8f37e6ee15f65aea4e69b0e5240cf7fa000a8581).
Both use packed points. The domain also changes, so each profile
generates its own keys and signatures from the benchmark inputs.

We ran twelve rounds on an Apple M4 Max with Go 1.27.3, one CPU per
benchmark and a 200 ms target, alternating which profile ran first.
The first run overlapped proof builds. We repeated it after the Goose
replay finished. The host remained busy, so the table includes
benchstat's uncertainty ranges from the repeat. Use these samples
only to compare the two profiles within this run.

| Operation | [v3 samples](../../raw/draw-v3-m4-max.txt) | [v4 samples](../../raw/draw-v4-m4-max.txt) | Change in time |
|---|---:|---:|---:|
| Scalar reduction | 348.5 ns ± 17% | 115.0 ns ± 24% | −67.02% |
| HD master | 2.636 µs ± 21% | 1.699 µs ± 22% | −35.55% |
| Hardened child | 4.442 µs ± 25% | 3.608 µs ± 26% | Inconclusive |
| Normal child | 298.7 µs ± 41% | 280.4 µs ± 42% | Inconclusive |
| Sign | 2.439 ms ± 18% | 2.134 ms ± 19% | Inconclusive |
| Verify | 1.764 ms ± 27% | 1.570 ms ± 25% | Inconclusive |
| Three-signer context | 4.240 ms ± 23% | 3.858 ms ± 25% | Inconclusive |

The [seven-bit fold](../specs/packed.md#why-66-bytes) uses five
multiply-adds and one correction. The master expansion now fits
in one SHAKE256 output block. Allocation counts stayed the same.
Signing used 96 fewer bytes per operation and verification used 32 fewer.

To reproduce, supply the same [HD benchmark](../../../bip32/benchmark_test.go)
to draft 3 with Go's `-overlay` flag or copy that test file into
its `bip32` directory. In each checkout run these benchmarks once
per round, appending the output to the corresponding sample file.

```sh
go test -run '^$' -bench '^BenchmarkScalar$/^(wide|Sign|Verify)$' -benchmem -cpu=1 -benchtime=200ms ./internal/curve
go test -run '^$' -bench '^BenchmarkHD$' -benchmem -cpu=1 -benchtime=200ms ./bip32
go test -run '^$' -bench '^BenchmarkNewContext$' -benchmem -cpu=1 -benchtime=200ms ./schnorr/musig2
benchstat docs/raw/draw-v3-m4-max.txt docs/raw/draw-v4-m4-max.txt
```

## Four doublings per window

We ran [the same benchmark](../../../schnorr/benchmark_test.go) at
`88cba29` and with [the tangent loop](points.md#four-doublings-per-window).
Both runs use a 256-bit challenge and the same message, key and auxiliary
bytes. We built the test binaries first, set `GOMAXPROCS=1` and alternated
which ran first in each of 12 pairs. Each sample ran for 600 ms on an
M4 Max with Go 1.27.3. Other jobs ran on the machine during the comparison.

| Public operation | [Before](../../raw/challenge-base-m4-max.txt) | [After](../../raw/challenge-tangent-m4-max.txt) | Time saved | Allocs/op before and after |
| --- | ---: | ---: | ---: | ---: |
| Verify | 374.3 µs | 315.6 µs | 15.67% | 7 |
| Sign | 615.5 µs | 553.1 µs | 10.14% | 31 |

Signing calls the verifier before returning. Its nonce and generator
multiplication paths are unchanged. The table compares two versions of
this library. It doesn't measure the standard library or a C implementation.

To repeat the comparison, copy `schnorr/benchmark_test.go` from this
revision into a clean checkout of `88cba29` first. That revision predates
the benchmark. Run the first command in each tree and check that both
`Verify` and `Sign` appear. The second command compares the saved samples.

```sh
go test ./schnorr -run '^$' -bench '^BenchmarkPublic$' -benchmem -cpu 1 -count 12 -benchtime 600ms
benchstat docs/raw/challenge-base-m4-max.txt docs/raw/challenge-tangent-m4-max.txt
```

## Short challenge

How much of verification time comes from hashing? In draft 5 we can
compute the same short challenge and run it through either multiplication
loop. The full loop handles the top bit and 130 four-bit windows.
The short loop starts at infinity and handles 64 windows. Both still
build a table for the public key and use the same generator table for $sG$.

| Schnorr verification | Median | Spread reported by benchstat |
|---|---:|---:|
| 66-byte challenge, full loop | 1,005 µs | ±6% |
| 32-byte challenge, full loop | 1,002 µs | ±8% |
| 32-byte challenge, short loop | 615 µs | ±7% |

The short loop took about 39% less time than the wide control on this
Apple M4 Max with Go 1.27.3. The machine was under load. These are
12 samples per variant of one verification with a 32-byte message.
The [measured control](https://github.com/Roasbeef/libp521/blob/53f98476a83cc1d8c08920dbde0baa3b359eefb0/internal/curve/challenge_test.go) used v5 framing
for both widths and separate nonce domains. It checks a valid signature
and a changed message before timing. A batch or partial signature can
multiply the challenge by a full-width weight, so this comparison only
measures individual Schnorr verification.

Replay the [samples](../../raw/challenge-m4-max.txt) from the repository root.

```sh
go test -run '^$' -bench '^BenchmarkChallengeVerify$' -cpu 1 -count=12 -benchtime=250ms -benchmem ./internal/curve > challenge.txt
benchstat challenge.txt
```

## Taking the low 521 bits

How much time do we save once SHAKE256 has returned the bytes?
[BenchmarkScalar](../../../internal/curve/mont_test.go) feeds the same
66-byte input to both functions. The wide version folds the seven
high bits into the residue. The masked version discards them. Both
return canonical scalars and allocate zero bytes.

| Conversion | Median ns/op | Range |
| --- | ---: | ---: |
| Full 528-bit reduction | 38.505 | 38.41–39.53 |
| Low 521 bits and one conditional subtraction | 33.955 | 33.95–34.00 |

That saves 4.55 ns per conversion, about 11.8% of the original time.
These [ten samples per function](../../raw/masked-scalar-m4-max.txt)
used Go 1.27.3 on an Apple M4 Max. They exclude hashing, HD derivation
and signing. The two functions generally produce different scalars.
See [the profile change](../specs/packed.md#why-66-bytes) before
comparing outputs.

```sh
go test -run '^$' -bench '^BenchmarkScalar$/(wide|masked)$' \
  -count=10 -benchtime=500ms -benchmem -cpu 1 ./internal/curve
```
