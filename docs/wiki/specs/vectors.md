# Replaying the SHAKE256 examples

For the current signer, [WaystoneVectors.lean](../../../lean/WaystoneVectors.lean)
writes [separate fixtures](../../../testdata/waystone). The [replay
instructions](waystone.md#what-do-the-checks-establish) cover both signing
methods, MuSig2 sessions and adaptor completions.

## Draft 6

Start with [one two-party signing round](packed.md#completing-the-signing-round).
Alice reserves a nonce pair before she knows Bob's key. Bob generates
his pair with the message and tweaked aggregate key in hand. Do the
signers agree on every byte?

1. [`extendedSession`](../../../lean/MuSigExtensions.lean) runs the checked
   protocol with tweaks 7 and 11. [Vectors.lean](../../../lean/Vectors.lean)
   prints six records.
2. [`musigPair`](../../../lean/Packed.lean) knows both secrets and can
   work directly with scalars. [PackedVectors.lean](../../../lean/PackedVectors.lean)
   runs this second calculation with a total tweak of 18.
3. [check.sh](../../../lean/check.sh) compares each output byte for byte
   with [tweaked.txt](../../../testdata/masked521/compact131/tweaked.txt).
4. At [`88cba29`](https://github.com/Roasbeef/libp521/blob/88cba2909059b9b554085a8a4d6020663c1f728e/protocols_test.go),
   `TestSessionVectors` compares the aggregate key, both public nonce
   pairs, both partial signatures and the final signature with that file.
   On this branch the [Go test](../../../protocols_test.go) instead reads
   the [Waystone fixtures](../../../testdata/waystone).

Run both checks from the repository root. The Lean replay covers both
profiles. In the [v6 compact fixtures](../../../testdata/masked521/compact131/),
`preprocess.txt` contains a final signature whose first byte is
`0x02`. It splits into `0x00` for the packed point and `0x01` for the
response. Compare the [expanded fixtures](../../../testdata/masked521/).
The keys, nonce pairs, partial signatures and adaptor pre-signatures
are identical. The HD tree uses the same v6 fixture in both builds.

```sh
./lean/check.sh
go test -count=1 -run '^TestSessionVectors$' -v .
```

### Derive two normal children

The [HD transcript](../../../testdata/masked521/hd.txt) starts with the
64 bytes from `00` through `3f` and visits `m`, `m/7'`, `m/7'/42` and
`m/7'/42/17`. Each step records the framed input, stream, reduced
scalar, identifier and both envelopes.

[`TestHDTranscript`](../../../bip32/extendedkey_test.go) neuters the
hardened child once. It derives 17 directly from the watcher's child 42
and checks the packed key and chain code against the private branch.
[`watch_path`](../../../lean-vcv/RelatedTree.lean) proves agreement for
arbitrary normal paths, including the first failing index.

```sh
go test -count=1 -run '^TestHDTranscript$' -v ./bip32
```

## Draft 1

Use the [original checkout](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a)
to reproduce the examples below.

Run `./lean/check.sh` from the root. It checks the Lean files, runs
[Vectors.lean](../../../lean/Vectors.lean) and compares stdout with
[the checked-in examples](../../../testdata/shake256.txt). Then run
`go test -run TestLeanVectors ./internal/curve ./bip32` to compare the Go outputs at each step.
Each line contains a label, one space and lowercase hex.

| Draft | Inputs | Outputs |
|---|---|---|
| [HD](hd.md) | Seed bytes 00 through 3f, then indices 0x80000007 and 42 | Each private node as S(d) followed by its chain code, then the last compressed public key |
| [Schnorr](schnorr.md) | Secret 3, auxiliary integer 4 in 32 bytes, ASCII message `libp521` | X-only public key and signature |
| [MuSig2](musig2.md) | Secrets 3 and 5 in order, 32-byte test integers 6 and 7 as freshness inputs, same message | Aggregate x, both public nonce pairs, both shares and the signature |

These small integers are reproducible test inputs only. Never use them
as actual secrets or freshness inputs.

The [executable spec](../../../lean/Spec.lean) evaluates successful
examples. It uses Jacobian mixed addition and natural-number arithmetic.
The [Jacobian formulas](../../../lean/Jacobian.lean) and
[521-bit loops](../../../lean/OracleLoop.lean) have proofs against
the curve group. The loop proof also checks the compressed parent
encoding used in normal derivation and the Schnorr oracle for valid
secrets and nonzero nonces.

For MuSig2 the oracle knows both secrets, so it can sum scalars before
multiplying by G. Its [combined signature proof](../../../lean/PairOracle.lean)
covers both nonce modes for nonzero aggregate key and nonce scalars
and a second secret below the order. The Go implementation adds
the public points. Agreement
checks these examples across different algorithms. It leaves the
universal group law, rejection behavior and fault handling to separate
proofs and tests.

[CheckDrafts.lean](../../../lean/CheckDrafts.lean) runs the
[inline algorithms](../../../lean/Drafts.lean) on valid and invalid
inputs. It checks watch-only derivation against a neutered child,
parses both envelope kinds, verifies single and batched signatures
and compares the public MuSig2 computations with the two-secret oracle.
[CheckExamples.lean](../../../lean/CheckExamples.lean) compares the
displayed definitions and proofs with their Lean sources. Run
`cd lean && lake build Proofs` to check the mathlib proofs as well.

## Batch verification

Run `go test -run TestBatchLeanVectors ./schnorr`. Pair `public` with
`signature` and `aggregate` with `combined` in that order. Both sign
`libp521`. With weights 1 and 2^520 + 2, the batch passes. Flipping
the low bit of the first message byte in either row alone must fail.
These weights exercise the high window and are for tests only.

## Public signing session

The [second transcript](../../../testdata/session.txt) uses secrets 3
and 5 in that order, a 32-byte message encoding 1 and 32-byte freshness
inputs encoding 8 and 9, all big-endian. Run
`go test -run TestSessionVectors .` to compare the aggregate key,
two public nonce pairs, two encoded shares and final signature through
the [public API](../implementation/packages.md). The replay script
regenerates every transcript.

The [preprocessing transcript](../../../testdata/preprocess.txt) uses
the same keys and digest with fresh inputs 10 and 11. Both sessions
omit `WithMessage`. The digest first enters the signing flow at `Sign`.
`TestPreprocessedSession` also pairs an early nonce with a peer that
already knows the digest.

## Adaptor signatures

[adaptor.txt](../../../testdata/adaptor.txt) comes from
`lean --run Vectors.lean adaptor`, which `./lean/check.sh` runs and
compares. Secret 3 pre-signs the ASCII message `libp521` with
auxiliary integer 4 in 32 bytes under adaptor secrets 5 and 7. The
labels `even` and `odd` name the parity of the carried nonce point R,
not of the adaptor point. For each, the file lists the compressed
adaptor point, the 133-byte pre-signature, the completed 132-byte
signature and the extracted 66-byte secret. Run
`go test -run TestAdaptorVectors ./schnorr` to rebuild each value
through the public API and check the completed signatures with the
unchanged `Verify`.

## Derivation transcripts and node encodings

[hd.txt](../../../testdata/hd.txt) records six fields at each node on
m/7'/42. The input is the exact framed byte string before SHAKE256.
The stream contains all 162 bytes returned by one squeeze. The scalar
is the reduced prefix, so at a child it is the tweak. The id is the
32-byte public key identifier. The private and public fields are the
147-byte provisional envelopes. See [P521-HD](hd.md) for the offsets.

Run `go test -run TestHDTranscript ./bip32` to reconstruct these records
from the Go derivation path. The [Lean replay](../../../lean/check.sh)
also checks that each inline Lean example in the three proposals occurs
in the compiled [specification](../../../lean/Spec.lean).
