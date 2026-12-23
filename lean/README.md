# P-521 in Lean

On this branch [Waystone.lean](Waystone.lean) defines both nonce
methods, the typed headers and the new challenge. [WaystoneProofs.lean](WaystoneProofs.lean)
checks the point and secret codecs. [WaystoneSignature.lean](WaystoneSignature.lean)
proves the 131-byte signature codec in both directions.
[WaystoneVerify.lean](WaystoneVerify.lean) connects the executable
verifier to the group equation. See how [VCVio uses the same check](../docs/wiki/verification/tweaked-schnorr.md#how-does-the-byte-verifier-fit-into-the-game).

Start with [`verify_concrete`](WaystoneConcrete.lean). It says exactly
when the executable verifier accepts three lists of unsigned bytes.
It uses [`verify_lists`](WaystoneRefinement.lean) and proves that the
predicate we export to Rocq uses equivalent operations. That fixes
every argument of the [acceptance rule](WaystoneDecision.lean),
including the [encodings](WaystoneWire.lean), [SHA256](WaystoneHash.lean)
and [affine formulas](WaystoneGroup.lean). Follow the [C parser and
verifier proofs](../lean-rocq/README.md) to see how Rocq checks the
same rule against Waystone's C contracts.

Run `./lean/check.sh` from the repository
root to compare [both signing paths](WaystoneVectors.lean) and the
[earlier fixtures](../testdata/masked521).

The draft 6 model uses [packed points](../docs/wiki/specs/packed.md).
[Spec.lean](Spec.lean) defines the transcripts. [Drafts.lean](Drafts.lean)
also describes rejection. [Packed.lean](Packed.lean) gives a second way to
calculate the successful examples.

How do we know that deriving a public child gives us the same key as
deriving the private child and then taking its public key? We can run both
paths on a [test vector](../testdata/masked521/hd.txt). In Lean, we can also state
what has to hold for *every* valid parent and tweak.

[Lean 4](https://lean-lang.org/doc/reference/latest/Introduction/) is
a programming language and a proof assistant. We use it to write
[an executable specification](Spec.lean) of the protocols. The
[vector generator](Vectors.lean) runs that code on fixed inputs and
writes out the bytes that our Go tests compare against. The proofs
refer to those same Lean definitions. For a two-party example, follow
[one MuSig2 session](../docs/wiki/specs/vectors.md) from the
nonce pairs to the final signature in Lean and Go.

How does Lean check an argument? Lean treats a mathematical claim
as a type. Proving the claim means constructing a value of that type,
called a *proof term*. You can write the term directly or give Lean
instructions called *tactics* to construct it. Either way, Lean’s
[kernel](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/)
checks the resulting term. We use [mathlib](https://leanprover-community.github.io/mathlib4_docs/)
for the underlying number theory and elliptic curve group laws.

## Follow a wallet derivation

Suppose a wallet hands a watch-only server an extended public key.
The server needs the next receive address. The wallet has the private
key and can derive the corresponding child independently. What makes
the two calculations agree?

For a normal child, both sides use the same packed parent public key, chain
code and index to derive a scalar called the *tweak*. Here’s the
[split in the executable specification](Spec.lean#L103).

```lean
def split (s : Profile) (label : String) (parts : List Bytes) : Nat × Bytes :=
  let buf := derive s 130 label parts
  (num (buf.extract 0 66) % 2^521 % n, buf.extract 66 130)
```

Read `def` as a function definition. Its result type, `Nat × Bytes`,
is a pair. We take the low 521 bits of the first 66 bytes as a scalar
modulo the group order $n$. The remaining 64 become the child chain code.
A hardened child uses the parent secret in the input, so the server
can't take that step.

Let $d$ be the parent secret, $t$ the tweak and $G$ the generator.
The wallet adds the scalars and then computes the public key. The
server already has $dG$ and adds the point $tG$. We want

$$
((d+t) \bmod n)G = dG + tG.
$$

## Read the theorem

Here’s the entire [P-521 proof of that equation](Group.lean#L35).

```lean
theorem public_derivation (d t : Nat) :
    ((d+t)%n) • generator = d • generator + t • generator :=
  hd_agreement generator generator_annihilated d t
```

* `(d t : Nat)` says the claim holds for any two natural numbers.
* `•` is scalar multiplication. For example, `3 • generator` is the
  point $G+G+G$.
* The equation before `:=` is the claim. The expression after it
  applies a more general proof to our generator and a fact about it.

Which fact? [`generator_annihilated`](Order.lean#L2745) says $nG=0$,
where zero denotes the point at infinity. Reducing $d+t$ modulo $n$
subtracts a multiple of $n$. On the curve that removes a multiple
of the identity point, so the public key stays the same.

Open [Proofs.lean](Proofs.lean#L55) to see how little else we need.

```lean
theorem hd_agreement (d t : Nat) : ((d+t)%n) • g = d • g + t • g := by
  rw [reduce_action g hg, add_smul]
```

Here `g` is any point satisfying the hypothesis `hg`, namely $ng=0$.
The `rw` tactic rewrites the goal twice. First `reduce_action` removes
the reduction modulo $n$. Then `add_smul` distributes scalar
multiplication over addition. Both sides now read $dg+tg$.

## What if the child is invalid?

Take $d=n-1$ and $t=1$. The wallet computes zero. The server adds
$-G$ and $G$ and reaches infinity. The equation holds, but neither
result can be used as a child key.

That distinction matters when reading a proof. The equation assumes
a common tweak and says nothing about a wallet's error handling. To
follow the rest of the argument, read these three results in order.

1. [`child_agreement`](HDPoint.lean#L89) recovers the parent point
   using its parity and compares the serialized child points. The
   missing encoding occurs exactly when the child scalar is zero.
2. [`privateChild` and `publicChild`](Drafts.lean#L60) show the actual
   checks in the executable model. The public path also rejects
   hardened indices.
3. [`normal_walk_exact`](DraftHD.lean#L85) proves that for a valid
   private parent and a path of normal indices, converting to public
   form before or after the walk gives the same result. This includes
   the chain code on success and the first failing index on error.

The [HD draft](../docs/wiki/specs/packed.md#hd-derivation) puts the algorithms and their
Lean statements side by side.

## What else can I check?

| Question | Start here |
| --- | --- |
| How do nine 64-bit words multiply modulo $2^{521}-1$? | Follow `mac_eq`, `row_eq` and `field_product` in [Field.lean](Field.lean). [Proofs.lean](Proofs.lean) proves field primality and inversion. |
| Why can we reduce scalars modulo $n$? | [Order.lean](Order.lean) certifies the generator calculation. [PrimeN.lean](PrimeN.lean) proves primality and [Group.lean](Group.lean) proves the exact order. [Cofactor.lean](Cofactor.lean) covers arbitrary curve points. |
| Why does a Schnorr response verify? | Compare `schnorr_response` in [Group.lean](Group.lean) with the [encoded response](Response.lean) and the [Schnorr draft](../docs/wiki/specs/packed.md#schnorr-and-batch-verification). |
| Can another 131-byte string encode the same signature? | [`Compact.unique`](Compact.lean) proves that two inputs decoding to the same nonce point bytes and response must be equal. `Compact.complete` proves that every signature accepted by the expanded verifier has a compact encoding. |
| Why do 64 four-bit windows suffice for $eP$? | [`shortChallenge_exact`](DraftLift.lean) reads the whole 32-byte reply. [`shortChallenge_lt`](PointModel.lean) bounds $e$ and [`schnorr_nonce_correct`](PointBridge.lean) proves the shorter scan computes $sG-eP$. |
| What does checking each MuSig2 share buy us? | Read [ShareCheck.lean](ShareCheck.lean) and [AggregateCheck.lean](AggregateCheck.lean) alongside the [MuSig2 draft](../docs/wiki/specs/packed.md#musig2). |

## Try it locally

From the repository root with [elan](https://github.com/leanprover/elan)
installed, run

```sh
./lean/check.sh
(cd lean && lake build Proofs)
```

Use a Git checkout containing [draft 1](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a). The example checker
reads the historical source with `git archive` to check the old drafts.

The [first command](check.sh) runs the executable specification, checks
excerpts in the drafts, regenerates the [vectors](../testdata/masked521/)
and compares them and the generator certificate byte for byte with the
checked-in files. Both generators also emit [compact final signatures](../testdata/masked521/compact131/)
with `--compact`. The extra pass keeps the original 132-byte representation
available for testing the arithmetic and adaptor pre-signatures. The second uses Lake, Lean’s build tool, to check the
[proof targets](lakefile.toml) with the pinned mathlib dependency.

Once the build finishes, try the zero-child example from the repository
root. This uses [the toolchain pinned here](lean-toolchain).

```sh
(cd lean && lake env lean --stdin <<'EOF'
import Group
open P521.Spec

#eval (n - 1 + 1) % n
#check public_derivation (n - 1) 1
#print axioms public_derivation
EOF
)
```

`#eval` computes the child scalar and prints `0`. `#check` shows the
equation specialized to that parent and tweak. `#print axioms` reports
which axioms the proof depends on, including dependencies of the
lemmas it uses. Here the list is `propext`, `Classical.choice` and
`Quot.sound`. The [audit in Group.lean](Group.lean) checks that list
for the selected theorems every time Lean compiles the file.

## Where do the other proofs fit?

The [Goose guide](../lean-goose/) follows a Go function through its
translation and proof. The [VCVio guide](../lean-vcv/) takes up the
security question. Given the public parent and information about
descendants, what can an observer learn about the secret? The
[proof catalog](../docs/wiki/verification/proof-catalog.md) maps
individual claims to their hypotheses and source files.
