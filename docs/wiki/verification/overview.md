---
title: From a residue to Go
type: verification
updated: 2026-12-11
sources: [docs/wiki/sources/references.md]
---

# From a residue to Go

The [field reduction](../implementation/field.md) gives us a first
contract. Given two arrays representing a and b in [0, p), multiplication
must return an array representing (a · b) % p. Canonical output matters.
An array containing p would satisfy a congruence test for zero and fail
a word-by-word comparison with zero.

There are three separate checks to run.

1. Prove the reduction identity and its bounds over natural numbers in Lean.
2. Interpret the little-endian words as a sum of powers of 2⁶⁴ times
   their coefficients. Prove that each multiply and carry preserves
   the running sum, then show that the shifts implement the split at bit 521.
3. Translate the Go bodies with Goose. Use Perennial to relate the arrays,
   loops and calls to the word model. Regenerate the translation during
   replay so a Go edit can't leave a passing proof about stale code.

The [reference projects](../sources/references.md) show how to pin the
translator alongside the program logic. A functional proof about translated
Go still leaves the compiler and timing behavior outside the theorem.

[Overview](../overview.md)

## What we can replay

[Field.lean](../../../lean/Field.lean) proves the correction bound and
the result of adding or subtracting represented integers. The `mac_eq`
and `row_eq` lemmas account for both halves of a word product and the
carry into the next column. Induction over the rows gives `field_product`.
The square proof separates the diagonal from the cross terms. The
`high_word` and `high_top` lemmas check the arithmetic of the split.

The inversion model proves that the chain computes x^(p-2) modulo p.
`inverse_of_fermat` takes x^(p-1) = 1 mod p as a hypothesis. We haven't
formalized primality or discharged that hypothesis for all nonzero inputs.

[Goose](../../../lean-goose/Code/github_com/roasbeef/libp521.lean)
translates all twelve Go functions and methods.
[Correction.lean](../../../lean-goose/Correction.lean) proves a Perennial
triple for `correction`. Given the package assumptions and a top word
below 1024, the returned word agrees with the arithmetic model.
The other eleven bodies still need refinement proofs, including the
array accesses, carry and borrow loops, encoding, and inversion schedule.

## Replay

Use Go 1.24 or later for the library. We ran the full replay with Go
1.27.3 and Lean 4.34.1. From the project root, with elan installed, run

```sh
git clone https://github.com/mit-pdos/perennial.git ../perennial-p521
git -C ../perennial-p521 checkout --detach 4b18a8f4bb14e57a2eec31007f881afa45711f2e
./lean-goose/check.sh ../perennial-p521
```

The [script](../../../lean-goose/check.sh) compares regenerated files
byte for byte and checks the [axiom list](../../../lean-goose/Audit.lean).
Some generated Perennial dependencies emit warnings about unfinished
proofs. The audit rejects any theorem on its list that depends on
`sorryAx` or any axiom outside `propext`, `Classical.choice` and
`Quot.sound`. The translator, Go semantics and package assumptions
remain part of the trust boundary.
