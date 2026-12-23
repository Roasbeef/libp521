# libp521

libp521 is an experimental Go implementation of the NIST P-521 curve
(secp521r1), three proposed Bitcoin protocols and an adaptor signature
prototype built on it. It uses
fixed-size limbs for field, scalar and point arithmetic. The root
module has no external Go dependencies or `math/big` dependency.

This branch uses the [Waystone signing draft](docs/wiki/specs/waystone.md).
A 66-byte public key and a 131-byte signature still take **197 bytes**
together. The new headers distinguish public keys, private keys and
signatures. Signatures, aggregate keys and nonce pairs are incompatible
with draft 6. Wallet derivation, SEC keys and ECDH stay on their previous
encodings.

**Experimental. Do not use real keys.** The P-521 drafts define new
transcripts and encodings. Their keys and signatures are incompatible
with existing Bitcoin ones. The complete Go refinement and concrete
primitive security arguments remain open. Timing behavior has not been
verified.

## What changes on P-521

| Protocol | Implemented draft changes | Open design or proof question |
|---|---|---|
| [HD derivation](docs/wiki/specs/hd.md), from BIP 32 | Expand 130 bytes and split them into a 66-byte tweak input and a 64-byte chain code. Preserve the parent point's parity for normal public derivation. Support private and public child paths, neutering and a provisional binary envelope specification. | Choose the final expansion primitive and text encoding. Prove the remaining Go refinement and broader related-key security. |
| [Schnorr](docs/wiki/specs/waystone.md), from BIP 340 | Use 66-byte packed keys and 131-byte `(R,s)` signatures. Keep masked-secret nonce generation, a 32-byte challenge and deterministic or reader-backed batches. | Review the new point encoding and close the concrete primitive and Go proof gaps. |
| [MuSig2](docs/wiki/specs/waystone.md#signing-together), from BIP 327 | Keep both signs, support ordered additive key tweaks and exchange 132-byte public nonce pairs. A signer can [reserve a pair](docs/wiki/specs/packed.md#reserving-before-the-roster-is-known) before learning the other keys or the message. | [Prove unforgeability against malicious cosigners](docs/wiki/verification/musig-short.md), settle the freshness rule and review packed roster ordering. |
| [Adaptor signatures](docs/wiki/specs/waystone.md#signing-together) | Use a 132-byte pre-signature with a packed nonce and complete it to an ordinary 131-byte Schnorr signature. | Bound forgeries that change the issued nonce. |

The [signer](internal/curve/waystone.go) expands tagged SHA256 by
default. Callers can select cSHAKE128 with `schnorr.WithCSHAKE128()`.
Both signers keep the low 521 bits of the nonce draw and reject zero
or values at least $n$. Both verify with the same tagged SHA256
challenge. [HD derivation](bip32/extendedkey.go) and MuSig2's own
hashes retain the v6 SHAKE256 expansion and conditional subtraction.

The exported packages are [key types](keys.go),
[HD derivation](bip32/extendedkey.go), [Schnorr](schnorr) and
[MuSig2](schnorr/musig2). They share
[internal/curve](internal/curve). Callers supply an `io.Reader`
for key generation, MuSig2 sessions and randomized Schnorr batches.
See the [package guide](docs/wiki/implementation/packages.md) for
the signing flow.

## Proof status

The [Waystone codec proofs](lean/WaystoneProofs.lean) cover typed
private keys and finite points. [Waystone.lean](lean/Waystone.lean)
checks the shared header and nonce range. The
[byte verifier](lean/WaystoneVerify.lean) accepts exactly the canonical
encodings that satisfy the group equation. Using it for the final check
in the [additive-tweak game](docs/wiki/verification/tweaked-schnorr.md#how-does-the-byte-verifier-fit-into-the-game)
preserves the win probability. The game still assumes fresh random
nonces and an ideal challenge oracle. The [Go tests](protocols_test.go)
compare both signing methods and MuSig2 sessions with [Lean vectors](testdata/waystone).
See [which proofs need to change](docs/wiki/specs/waystone.md#which-proofs-need-to-change)
for the remaining work.

[Lean and Rocq](lean-rocq/README.md) now check both verifiers against
[one rule](lean/WaystoneDecision.lean) that includes SHA256 and the
curve arithmetic. We prove both directions, so this covers rejected
inputs too. The C result applies to the parser and verifier under
their VST contracts. We still rely on the translation between proof
assistants and the interpretation of the primitive operations.

### Draft 6 proof inventory

The following Goose and VCVio claims refer to [draft 6](docs/wiki/specs/packed.md).
Start with [one parity bit](lean/PackedBytes.lean), follow it through
[Goose](lean-goose/PackedPoint.lean), then see how it changes the
[security experiments](docs/wiki/verification/vcvio.md#packed-points).
See [security proof gaps](docs/wiki/open-questions.md#security-proof-gaps)
for the exact limits of each game. [Both Lean generators](docs/wiki/specs/vectors.md#draft-6)
reproduce the [expanded fixtures](testdata/masked521/) and
[compact final signatures](testdata/masked521/compact131/).
The [original x-only proofs](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a) remain replayable at that revision.

| Area | Established | Remaining boundary |
|---|---|---|
| Curve and Go bodies | Lean proves field, scalar and group identities. [Goose proofs](docs/wiki/verification/coverage.md) cover packing, parsing and the signing, batch, derivation and session paths. | Go array equality, slice conversion, SHAKE256 and caller I/O retain explicit premises. Compiler behavior and timing are outside the model. |
| [Schnorr](lean-vcv/CompactWire.lean) | A bounded, adaptive byte-level EUF-CMA experiment with compact replies reduces a fresh-message forgery to P-521 discrete log in the ideal-XOF model. We count [prefix reads](lean-vcv/SchnorrWireBudget.lean) and [candidate checks](lean-vcv/SchnorrCost.lean). | Concrete SHAKE256 security and total runtime of the solver. |
| [HD](lean-vcv/RelatedTree.lean) | Watch-only paths can start from prior public results. Private disclosures must start with a hardened child of one master. [A normal path](lean-vcv/NormalExposure.lean) shows why independent replacement fails. | Private paths with a normal prefix, multiple masters and wallet metadata. |
| [MuSig2](docs/wiki/verification/musig2-security.md) | The [online game](lean-vcv/MuSigAGMLazyRecord.lean) shares one byte oracle across all roles. For declared wins, Lean bounds the cost of private probes, repeated seeds and nonce reduction. | [Malicious cosigners](https://github.com/Roasbeef/libp521/issues/3). Bound [dependent equations](docs/wiki/verification/musig2-security.md#what-does-the-online-bound-leave-open), settle first use and prove solver efficiency. |
| [Adaptors](lean-vcv/AdaptorAdaptive.lean) | With adaptive signing and pre-signing requests, completing a fresh challenge with its original packed nonce reduces to discrete log. | Bound success with a different nonce and connect [Go contracts](docs/wiki/verification/coverage.md#adaptorgo) to the verifier equations. |

The [interactive VCVio walkthrough](docs/wiki/verification/vcvio.md)
intersperses equations, Lean theorems and runnable exercises.
The [proof inventory](docs/wiki/verification/coverage.md) follows
individual Go bodies through the models and audit. The [wiki](docs/wiki/overview.md)
connects implementation notes to the three drafts.

## Performance against Go P-521

The protocol timings below predate the Waystone port.
In a preliminary [12-sample verification benchmark](docs/wiki/implementation/benchmarks.md#short-challenge),
the median fell from 1,005 µs to 615 µs. Verification with the 32-byte challenge and the full loop took
1,002 µs. The saving comes from processing 64 four-bit windows for
$eP$ in the verifier. Nonces and responses still span the full group.

The [affine comparison](docs/wiki/implementation/benchmarks.md#paired-squaring)
used Go 1.27.3 on an Apple M4 Max. Each entry is the median of 15
interleaved 300 ms samples. The generator table was initialized before
timing. The same script measures btcec secp256k1 with its own 256-bit
scalar, so that column gives Bitcoin implementation context.

| Operation | libp521 ns/op | Go `elliptic.P521()` ns/op | btcec secp256k1 ns/op |
|---|---:|---:|---:|
| G + P | 22,810 | 28,966 | 8,470 |
| 2P | 22,762 | 28,182 | 8,338 |
| kG | 112,970 | 187,825 | 20,773 |
| kP | 468,732 | 646,519 | 73,036 |

The [point implementation](docs/wiki/implementation/points.md#reusing-a-field-element)
took 39.9% less time for kG and 27.5% less for kP than Go P-521.
Addition and doubling took 21.3% and 19.2% less time. All four
libp521 operations reported zero timed allocations. These are native
field measurements on one arm64 machine. The comparison curves use
big integers at the API boundary.

We also [reran the comparison with Montgomery scalar arithmetic](docs/wiki/implementation/benchmarks.md#combined-scalar-and-point-operations).
The combined build took 113.21 µs for kG and 470.79 µs for kP.

The generator uses signed five-bit windows. Its table takes 360 KiB
and a median of 1.14 ms to build. Variable-base multiplication
uses four-bit windows. Run `./bench/compare.sh` for a fresh
comparison. The [raw samples and method](docs/wiki/implementation/benchmarks.md)
cover earlier iterations and host variation.

We also compared the [Montgomery scalar arithmetic](internal/curve/mont.go)
with the previous bit loops on an M4 Max. Multiplying two scalars
modulo the group order went from 32.8 µs to 240 ns. Internal Schnorr
signing took 11.7% less time and weighted verification of 32 signatures
took 19.9% less. The result for a single verification was inconclusive.
These [six paired runs](docs/wiki/implementation/benchmarks.md#scalar-arithmetic-modulo-the-group-order)
measure a different operation from multiplying a point by a scalar.

With packed points on both sides, [the 66-byte draw comparison](docs/wiki/implementation/benchmarks.md#packed-points-with-66-byte-draws)
measured 67% less time for scalar reduction and 36% less for HD master
derivation. The host was busy. Signing, verification and child derivation
results were inconclusive.

## Reproduce the checks

From a Git checkout containing the [draft 1 revision](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a), with Go 1.24 or newer for the library,
run the following. The separate [benchmark module](bench/go.mod)
uses Go 1.26.10 or newer and pins btcec/v2.

```sh
(cd internal/curve && go run gen.go -check)
go test ./...
go vet ./...
go test -race -tags stdlib ./...
./lean/check.sh
(cd lean && lake build Proofs)
# The byte-level security games still use draft 6.
(cd lean-vcv && lake build Security)
```

The `stdlib` test tag enables differential checks against
`elliptic.P521()`. The [Goose replay instructions](lean-goose/README.md#replay-the-proofs)
list its pinned Perennial checkout and external Go semantics premises.
The root module's dependency check is `go list -deps ./...` followed
by a search for `math/big`.
