# Following a Go function into Lean

Take [`mac` in field.go](../internal/curve/field.go). It multiplies two
64-bit words, adds an accumulator and a carry, and returns two words.
How do we know we kept every bit?

**Goose** is a translator for Go programs. It reads the Go we ship and
expresses the supported code in **GooseLang**, a small programming
language whose execution rules live in Lean. That lets us ask Lean a
question about the implementation. When Go adds a word to the low half
of a product, does the carry actually reach the high half?

We use [Perennial](https://github.com/mit-pdos/perennial/tree/4b18a8f4bb14e57a2eec31007f881afa45711f2e)
to reason about the translated program. It supplies a model of Go
operations and proof rules for calls, loops, memory and other effects.
It builds on [Iris](https://github.com/leanprover-community/iris-lean),
a logic that lets us specify which memory a function can read or change.
Lean checks the proofs we write using those rules.

## Why translate the Go?

In [the arithmetic model](../lean/Field.lean), we can multiply two
natural numbers and split the result into words. In Go, we have to
choose the order of the instructions, save intermediate values and
propagate carries ourselves. Suppose we left out the first update to
`hi` below. The mathematical identity would still hold in the model.
The Go function would give the wrong answer whenever that addition
carried.

```go
func mac(a, b, t, c uint64) (uint64, uint64) {
	hi, lo := bits.Mul64(a, b)
	lo, k := bits.Add64(lo, t, 0)
	hi, _ = bits.Add64(hi, 0, k)
	lo, k = bits.Add64(lo, c, 0)
	hi, _ = bits.Add64(hi, 0, k)
	return hi, lo
}
```

Try $a=2^{64}-1$, $b=1$, $t=1$ and $c=0$. The product fills the low
word. Adding one wraps it to zero and sets the carry. The next line
must put that one in the high word. The answer is `(1, 0)`.

A test can check that example. The theorem we want covers **every**
choice of the four 64-bit inputs, including the case where all four
are maximal.

$$
\mathrm{lo} + 2^{64}\mathrm{hi} = ab + t + c.
$$

## What Goose generates

Start at [`mac.impl` in the generated curve package](Code/github_com/roasbeef/libp521/internal/curve.lean#L2502).
The first few lines introduce the four arguments. Look for `GoLoad`
to see the reads of `a` and `b`, then `FuncResolve` for the call to
`bits.Mul64`. The following `Fst` and `Snd` select the two return values.
These steps make the evaluation order and assignments explicit.

When following a call, it helps to know which files to read.

| Where | Who writes it | What it contains |
|---|---|---|
| [Code](Code/) | `goose` with our [translation settings](Code/github_com/roasbeef/libp521/internal/curve.toml) | Go declarations and the selected function bodies expressed in GooseLang. |
| [GeneratedProof](GeneratedProof/) | `proofgen` | Definitions and lemmas for working with Go types in proofs, such as [the fields of a curve point](GeneratedProof/github_com/roasbeef/libp521/internal/curve.lean). |
| [Mac.lean](Mac.lean), [Product.lean](Product.lean), [FieldMul.lean](FieldMul.lean) | libp521 contributors | The specifications and proofs that connect those programs to the arithmetic. |

## How to read a proof

Open [`wp_mac`](Mac.lean#L43). The prefix `wp` stands for *weakest
precondition*. We start with a result we want and prove that the
assumptions the caller supplies suffice to establish it. Read the
statement as a contract with three parts.

1. The first `{{ ... }}` says the curve package has been initialized.
2. The expression between the braces calls the translated `mac` on the
   four input words.
3. The second `{{ ... }}` names the returned words and states the
   equation above. The `.toNat` conversions let us compare the result
   using natural numbers, so a lost carry can't disappear behind
   another 64-bit wraparound.

Here are the first four lines of the proof.

```lean
  wp_start
  wp_auto
  wp_apply math.bits.Mul64.wp_proof
  iterate 4 wp_apply wp_add64
```

`wp_start` opens the function body. `wp_auto` handles routine program
steps. Each `wp_apply` uses a result about a callee. Count the four
calls to `bits.Add64` in Go, then look at the last line above.
The rest of the proof accounts for the carries. In particular,
[`mac_bound`](../lean/Field.lean#L43) shows why Go can discard the
carry out of the high word. Even the largest possible sum fits.

$$
(2^{64}-1)^2 + 2(2^{64}-1) = 2^{128}-1.
$$

## From one word to a field element

P-521 uses nine 64-bit words per field element in this library.
[Product.lean](Product.lean) uses `wp_mac` to account for one step
of a multiplication row. [FieldMul.lean](FieldMul.lean) combines
the rows and applies [the reduction proof](Reduce.lean). For inputs
below $p=2^{521}-1$, the result decodes to their product modulo $p$.

There’s another question once we start passing pointers. What happens
to the inputs when we write the result? In [`wp_field_mulTo`](FieldMul.lean#L15),
the caller supplies three separate arrays.

```lean
z ↦ old ∗ x ↦ array.mk 9 a ∗ y ↦ array.mk 9 b
```

Read `z ↦ old` as ownership of the array at `z` with its old contents.
The `∗` separates the memory each assertion describes. After the call,
the proof gives back the two input arrays unchanged and the product at
`z`. This contract requires separate storage. It does not establish
what happens if the caller passes the same pointer for `z` and `x`.

The challenge loop does use that alias. In
[`fourDoubles`](../internal/curve/tangent.go), `z.mulTo(&z, &n)` updates
the scale in place. [`wp_field_mulLeft`](TangentAlias.lean) proves that
all input reads finish before the product overwrites the left operand.
[`wp_point_fourDoubles`](TangentBody.lean) uses this result to follow
the four steps, including the correction at infinity. The
[group proof](../lean/Tangent.lean) explains why they represent $16P$.

This checkout tracks the [packed profile](../docs/wiki/specs/packed.md).
For example, [PackedPoint.lean](PackedPoint.lean) proves what
`curve.Pack` and `curve.Unpack` do to the first byte. Unpacking removes
only bit 527. If a reserved bit is set, the field decoder still sees it
and rejects the input. [Verify.lean](Verify.lean) compares all 66 bytes
of the reconstructed nonce, including parity.

The v6 profile also reads 66 bytes for each scalar draw. Both
[`hashScalar`](HashScalar.lean) and the [HD split](Split.lean) keep
the low 521 bits. Since $2^{521} < 2n$, adding zero with `scalar.add`
reduces the result modulo the group order $n$ in one conditional
subtraction.

[Wide.lean](Wide.lean) proves both operations on the same input.
For example, if the input encodes $2^{521}$, `maskedScalar` returns
zero. The general-purpose [`reduceWide`](../internal/curve/expand.go)
keeps all 528 bits and returns $2^{521}-n$.

## The final signature on the wire

[CompactSignature.lean](CompactSignature.lean) follows both copies in
the Go codec. A 131-byte signature shares one header between the packed
nonce and the response. When we unpack it, we remove just the response
bit from the nonce header. A set bit in positions 2 through 6 therefore
survives the copy, and the point decoder rejects it.

[CompactWire.lean](CompactWire.lean) connects the copies to the
[Lean codec](../lean/Compact.lean). Its `compact_expand` theorem shows
that every accepted signature serializes to exactly the same bytes.
The verifier still hashes the reconstructed 66-byte nonce point. The
132-byte internal pair stays useful for arithmetic and for checking
the MuSig2 combiner's cached result.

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

What if we drop that first carry update in Go? The regenerated
`mac.impl` would differ from the checked-in copy, so the replay would
stop at the comparison. Updating the translation would expose the
changed program to `wp_mac`. The example above gives a counterexample
to its postcondition, so we couldn't prove the same result for that
program.

## How far does the proof go?

Consider [the Schnorr challenge](Challenge.lean#L14). The theorem
relates the scalar returned by Go to the [Lean specification](../lean/Spec.lean)
for the packed nonce, packed public key and message in that order.
What lets the verifier stop after just 64 four-bit windows?

1. [The decoder](Wide.lean#L242) reads four words from the 32-byte
   expansion. Its other five words stay zero.
2. [The verifier](Verify.lean) uses the bound $e < 2^{256}$ to call
   [the short multiplication loop](PointMul.lean#L253). Its initial
   accumulator is the point at infinity, since $e / 16^{64}$ rounds
   down to zero.
3. The [MuSig2 partial check](CheckPartial.lean) multiplies $e$ by
   a key coefficient first. That product can span the full scalar
   field, so the proof still uses the full multiplication loop there.

Read the arguments above the first pair of braces in `wp_challenge`.
They include a contract for the 32-byte expansion and a rule for
converting a slice to a 32-byte array. The verifier separately uses
the 66-byte conversion for packed points and responses. A proof
can pass the axiom audit while still requiring those hypotheses. The
[coverage table](../docs/wiki/verification/coverage.md) lists the
premises for individual Go bodies.

The MuSig2 combiner runs the signature parser after verification.
[CachedSignature.lean](CachedSignature.lean) takes `PreparationSound` as
a premise for the successful path. The exact statement is proved as
[`Batch.prepare_rejects`](../lean/BatchInput.lean) in the mathlib build.
The premise connects two separate builds. The all-zero packed point
is finite, so [nonce registration](Register.lean) tracks which slots
are occupied before comparing their contents.

For a nonce published before the roster is known, follow
[`wp_gen_nonces`](Reservation.lean) to `wp_reserve`. The flag and both
scalars belong to a single reservation. [`nonceGuard`](NonceGuard.lean)
lets only the first claimant take those resources. That caller clears
the stored scalars even if the roster check fails. See the
[inventory](../docs/wiki/verification/coverage.md#musig2-reservations-and-additive-tweaks)
for the remaining ownership and constructor obligations.

For adaptor signatures, follow [the parser](PreSignatureBytes.lean)
through [verification](PrePublic.lean) and [checked completion](AdaptCheckedPublic.lean).
On successful [extraction](AdaptPublic.lean), the proof also shows why
the private key parser accepts the recovered scalar. The separate
[VCVio experiment](../lean-vcv/AdaptorPair.lean) explains why two
valid responses with the same packed nonce reveal that scalar.

Replaying the translation catches a stale copy of the Go code. We
still rely on the translator and Perennial’s model of Go. These proofs
also leave the compiler, machine code and timing behavior outside their
scope.

See the [replay notes](../docs/wiki/verification/overview.md#replay)
for tool versions and warnings. For a guided next step, follow [one field product](../docs/wiki/implementation/field.md)
or try [Perennial’s Lean proof tutorial](https://github.com/mit-pdos/perennial/blob/4b18a8f4bb14e57a2eec31007f881afa45711f2e/docs/PERENNIAL_PROOF_TUTORIAL.md).
The [proof catalog](../docs/wiki/verification/proof-catalog.md) covers
the rest of the implementation. The [VCVio walkthrough](../docs/wiki/verification/vcvio.md)
asks a different question. Given the protocol and its assumptions,
how likely is a forgery?
