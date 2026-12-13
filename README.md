# libp521

libp521 is an experimental Go implementation of the NIST P-521 curve
(secp521r1), three proposed Bitcoin protocols and an adaptor signature
prototype built on it. It uses
fixed-size limbs for field, scalar and point arithmetic. The root
module has no external Go dependencies or `math/big` dependency.
[Lean 4](lean/Proofs.lean) specifies the arithmetic and protocols.
[Goose and Perennial](docs/wiki/verification/overview.md) connect
translated Go bodies to those models under the stated premises.
[VCVio](docs/wiki/verification/vcvio.md) checks security arguments in
ideal-oracle games.

**Experimental. Do not use real keys.** The P-521 drafts define new
transcripts and encodings. Their keys and signatures are incompatible
with existing Bitcoin ones. The complete Go refinement and concrete
SHAKE256 security arguments remain open. Timing behavior has not been
verified.

## What changes on P-521

| Protocol | Implemented draft changes | Open design or proof question |
|---|---|---|
| [HD derivation](docs/wiki/specs/hd.md), from BIP 32 | Expand 162 bytes and split them into a 98-byte wide tweak input and a 64-byte chain code. Preserve the parent point's parity for normal public derivation. Support private and public child paths, neutering and a provisional binary envelope specification. | Choose the final expansion primitive and text encoding. Prove the remaining Go refinement and broader related-key security. |
| [Schnorr](docs/wiki/specs/schnorr.md), from BIP 340 | Use 66-byte x-only keys and 132-byte `(r,s)` signatures. Keep even-y normalization, masked-secret nonce generation, wide challenge reduction and randomized batch verification. | Decide whether x-only keys suit P2MR and close the concrete primitive and Go proof gaps. |
| [MuSig2](docs/wiki/specs/musig2.md), from BIP 327 | Aggregate an ordered roster with P-521 weights. Generate two wide nonces per session. Let signers publish nonces before learning the message, then bind the message at signing. Consume a nonce after any signing attempt. | Prove unforgeability against malicious cosigners, settle the freshness rule and decide whether aggregate keys should retain parity. |
| [Adaptor signatures](docs/wiki/specs/adaptor.md) | Use a 133-byte pre-signature with a compressed nonce and complete it to an ordinary 132-byte Schnorr signature. | Prove the new Go functions through Goose and settle the adaptor security model. |

The [expansion profile](docs/wiki/specs/expansion.md) currently uses
domain-separated SHAKE256 and wide reduction. The drafts leave
HKDF-SHA512 with expansion as an open alternative. Changing the
profile changes keys and signatures. All three proposals are local,
unnumbered BIP-style drafts with typeset algorithms, Lean code,
test vectors and expandable proof sections.

The exported packages are [key types](keys.go),
[HD derivation](bip32/extendedkey.go), [Schnorr](schnorr) and
[MuSig2](schnorr/musig2). They share
[internal/curve](internal/curve). Callers supply an `io.Reader`
for key generation, MuSig2 sessions and randomized Schnorr batches.
See the [package guide](docs/wiki/implementation/packages.md) for
the signing flow.

## Proof status

| Area | Established | Remaining boundary |
|---|---|---|
| Curve and Go bodies | Lean proves P-521 arithmetic, point operations and protocol models. Goose translates all 131 named library functions and methods. The [inventory](docs/wiki/verification/coverage.md) records 61 audited body proofs under their stated input and semantics assumptions, with 57 conditional results. | The 13 new adaptor functions have no Goose proofs yet. Array equality, slice conversion, SHAKE256 callback and caller I/O premises remain for other bodies. A complete end-to-end Go refinement is not yet proved. |
| [Schnorr](lean-vcv/SchnorrEnd.lean) | A bounded, adaptive byte-level EUF-CMA experiment reduces a fresh-message forgery to P-521 discrete log in the ideal-XOF model. It accounts for nonce masking, x-only normalization and wide-draw bias. | Concrete SHAKE256 security and a runtime bound for the reduction. |
| [HD](lean-vcv/TreeExposure.lean) | Adaptive paths below hardened children of one master have a bound for seed guesses, wide-draw bias and P-521 discrete-log recovery. | General related-key exposure across arbitrary trees and remaining implementation premises. |
| [MuSig2](lean-vcv/MuSigRawLive.lean) | The peer can read from the [same byte table](docs/wiki/verification/vcvio.md#what-if-bob-guesses-a-nonce-input) as nonce generation, signing and verification. Lean bounds aggregate extraction for bounded XOF reads, including the average over setups, and [separates the freshness rules](lean-vcv/MuSigScope.lean). | [Malicious cosigners](https://github.com/Roasbeef/libp521/issues/3). Simulate the signer without its secret, unify the remaining XOF domains, bound roster collisions and isolate the honest signer's scalar. |

The [interactive VCVio walkthrough](docs/wiki/verification/vcvio.md)
intersperses equations, Lean theorems and runnable exercises.
The [proof catalog](docs/wiki/verification/proof-catalog.md) follows
individual Go bodies through the models and audit. The [wiki](docs/wiki/overview.md)
connects implementation notes to the three drafts.

## Performance against Go P-521

The most recent recorded [affine comparison](docs/wiki/implementation/benchmarks.md#affine-comparison-at-9625650)
used Go 1.27.3 on an Apple M4 Max. Each entry is the median of five
interleaved 300 ms samples. The generator table was initialized before
timing. The same script measures btcec secp256k1 with its own 256-bit
scalar, so that column gives Bitcoin implementation context.

| Operation | libp521 ns/op | Go `elliptic.P521()` ns/op | btcec secp256k1 ns/op |
|---|---:|---:|---:|
| G + P | 27,882 | 28,241 | 7,751 |
| 2P | 27,514 | 27,303 | 7,665 |
| kG | 162,602 | 181,339 | 19,731 |
| kP | 706,586 | 628,899 | 70,148 |

Fixed-base multiplication was 10.3% faster than Go P-521 in that run.
Variable-base multiplication was 12.4% slower. Addition and doubling
were within 1.3%, with overlapping addition samples. All four libp521
timed operations reported zero allocations. These figures are from
commit `9625650`, so rerun them when assessing a later optimization.
The current generator table adds about 360 KiB and a measured 4.28 ms
to package initialization. Run `./bench/compare.sh` for a fresh
comparison. The [raw samples and method](docs/wiki/implementation/benchmarks.md)
cover earlier iterations and host variation.

We also compared the [Montgomery scalar arithmetic](internal/curve/mont.go)
with the previous bit loops on an M4 Max. Multiplying two scalars
modulo the group order went from 32.8 µs to 240 ns. Internal Schnorr
signing took 11.7% less time and weighted verification of 32 signatures
took 19.9% less. The result for a single verification was inconclusive.
These [six paired runs](docs/wiki/implementation/benchmarks.md#scalar-arithmetic-modulo-the-group-order)
measure a different operation from multiplying a point by a scalar.

## Reproduce the checks

From the repository root, with Go 1.24 or newer for the library,
run the following. The separate [benchmark module](bench/go.mod)
uses Go 1.26.10 or newer and pins btcec/v2.

```sh
(cd internal/curve && go run gen.go -check)
go test ./...
go vet ./...
go test -race -tags stdlib ./...
./lean/check.sh
(cd lean && lake build Proofs)
(cd lean-vcv && lake build Security)
./lean-goose/check.sh ../perennial-goose
```

The `stdlib` test tag enables differential checks against
`elliptic.P521()`. The [Goose replay instructions](docs/wiki/verification/overview.md#replay)
list its pinned Perennial checkout and external Go semantics premises.
The root module's dependency check is `go list -deps ./...` followed
by a search for `math/big`.
