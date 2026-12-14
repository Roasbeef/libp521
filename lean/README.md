# P-521 in Lean

The active model uses [packed points](../docs/wiki/specs/packed.md).
[Spec.lean](Spec.lean) defines the transcripts. [Drafts.lean](Drafts.lean)
also describes rejection. [Packed.lean](Packed.lean) gives a second way to
calculate the successful examples.

How do we know that deriving a public child gives us the same key as
deriving the private child and then taking its public key? We can run both
paths on a [test vector](../testdata/packed/hd.txt). In Lean, we can also state
what has to hold for *every* valid parent and tweak.

For a parent scalar $d$, a common tweak $t$ and the generator $G$ of order
$n$, the two paths meet at

$$
((d+t) \bmod n)G = dG + tG.
$$

Start with `public_derivation` in [Group.lean](Group.lean). Then read
`child_agreement` in [HDPoint.lean](HDPoint.lean) to see how the argument
handles point representations. What happens if the child scalar is zero?
The public calculation reaches infinity. See `zero_child` in the same
file. The [HD draft](../docs/wiki/specs/packed.md#hd-derivation) specifies what the wallet
does in that case and how each side gets the same tweak.

## What else can I check?

| Question | Start here |
| --- | --- |
| How do nine 64-bit words multiply modulo $2^{521}-1$? | Follow `mac_eq`, `row_eq` and `field_product` in [Field.lean](Field.lean). [Proofs.lean](Proofs.lean) proves field primality and inversion. |
| Why can we reduce scalars modulo $n$? | [Order.lean](Order.lean) certifies the generator calculation. [PrimeN.lean](PrimeN.lean) proves primality and [Group.lean](Group.lean) proves the exact order. [Cofactor.lean](Cofactor.lean) covers arbitrary curve points. |
| Why does a Schnorr response verify? | Compare `schnorr_response` in [Group.lean](Group.lean) with the [encoded response](Response.lean) and the [Schnorr draft](../docs/wiki/specs/packed.md#schnorr-and-batch-verification). |
| What does checking each MuSig2 share buy us? | Read [ShareCheck.lean](ShareCheck.lean) and [AggregateCheck.lean](AggregateCheck.lean) alongside the [MuSig2 draft](../docs/wiki/specs/packed.md#musig2). |

## Run it

From the repository root with [elan](https://github.com/leanprover/elan)
installed, run these checks independently.

```sh
./lean/check.sh
(cd lean && lake build Proofs)
```

Use a Git checkout containing [draft 1](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a). The example checker
reads the historical source with `git archive` to check the old drafts.
It checks the packed examples against this checkout.

The [first command](check.sh) runs the executable specification, checks
examples in the drafts, regenerates the [vectors](../docs/wiki/specs/vectors.md)
and compares them and the generator certificate byte for byte with the
checked-in files. The second builds the [Lean proof targets](lakefile.toml)
with the pinned mathlib dependency.

A group equation alone tells us neither how Go handles the input bytes
nor how likely a forgery is. Follow the [Goose proofs](../lean-goose/)
for the Go implementation and the [VCVio walkthrough](../docs/wiki/verification/vcvio.md)
for the security experiments. The [proof inventory](../docs/wiki/verification/coverage.md)
maps individual claims to their hypotheses and source files.
