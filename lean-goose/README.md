# Following a Go function into Lean

This checkout tracks the [packed profile](../docs/wiki/specs/packed.md).
For example, [PackedPoint.lean](PackedPoint.lean) proves what
`curve.Pack` and `curve.Unpack` do to the first byte. Unpacking removes
only bit 527. If a reserved bit is set, the field decoder still sees it
and rejects the input. [Verify.lean](Verify.lean) compares all 66 bytes
of the reconstructed nonce, including parity.

Take [`mac` in field.go](../internal/curve/field.go). It multiplies two
64-bit words, adds an accumulator and a carry, and returns two words.
How do we know we kept every bit?

$$
\mathrm{lo} + 2^{64}\mathrm{hi} = ab + t + c.
$$

The right side is ordinary integer arithmetic. Even if all four inputs
are $2^{64}-1$, the result still fits in 128 bits. Here’s how we check
that the Go code computes those two words.

1. Find `mac` in the [Goose translation](Code/github_com/roasbeef/libp521/internal/curve.lean).
   Goose turns the Go body into a program we can reason about in Lean.
2. Open [Mac.lean](Mac.lean) at `wp_mac`. The first pair of braces states
   the precondition, which includes package initialization. The last pair
   specifies what the caller gets back. The proof applies Perennial’s rule
   for `bits.Mul64`, accounts for the carries from `bits.Add64` and uses
   [`mac_bound`](../lean/Field.lean) to rule out overflow.
3. Follow the calculation up to [`wp_field_mul`](FieldMul.lean). Given
   two nine-word inputs that each represent an integer below $p$, the
   returned words decode to their product modulo $p = 2^{521}-1$.

## Replay the proofs

From the libp521 root with Go, Git and [elan](https://github.com/leanprover/elan)
installed, use a separate checkout of [Perennial](https://github.com/mit-pdos/perennial).
```sh
git clone https://github.com/mit-pdos/perennial.git ../perennial-p521
git -C ../perennial-p521 checkout --detach 4b18a8f4bb14e57a2eec31007f881afa45711f2e
./lean-goose/check.sh ../perennial-p521
```

For [draft 1](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a), export the matching Go and Lean trees together.

```sh
v1=$(mktemp -d)
git archive 514e95eb571c7954e773dbfc6953d51299dde70a | tar -x -C "$v1"
"$v1/lean-goose/check.sh" ../perennial-p521
```

The [replay script](check.sh) checks the pin and toolchain, rebuilds
Goose and proofgen, and compares their output byte for byte with
[Code](Code/) and [GeneratedProof](GeneratedProof/). It then checks the
handwritten proofs. [Audit.lean](Audit.lean) rejects dependencies on
unapproved axioms, including `sorryAx`, for the results it lists.

## How far does the proof go?

The MuSig2 combiner runs the signature parser after verification.
[CachedSignature.lean](CachedSignature.lean) takes `PreparationSound` as
a premise for the successful path. The exact statement is proved as
[`Batch.prepare_rejects`](../lean/BatchInput.lean) in the mathlib build.
The premise connects two separate builds. The all-zero packed point
is finite, so [nonce registration](Register.lean) tracks which slots
are occupied before comparing their contents.

For adaptor signatures, follow [the parser](PreSignatureBytes.lean)
through [verification](PrePublic.lean) and [checked completion](AdaptCheckedPublic.lean).
On successful [extraction](AdaptPublic.lean), the proof also shows why
the private key parser accepts the recovered scalar. The separate
[VCVio experiment](../lean-vcv/AdaptorPair.lean) explains why two
valid responses with the same packed nonce reveal that scalar.

The [coverage table](../docs/wiki/verification/coverage.md) distinguishes
translated bodies, proved results and conditional results. For example,
a proof can describe which bytes Go passes to SHAKE256 while assuming a
contract for the hash function. Array equality, slice conversions and
caller-provided I/O also appear as premises. The translator, Go semantics,
compiler and timing behavior remain outside the scope of these checks.

See the [replay notes](../docs/wiki/verification/overview.md#replay)
for tool versions and warnings. The [mathematical model](../lean/) and
[security experiments](../lean-vcv/) answer separate questions about
the equations and the assumptions behind the protocols.
