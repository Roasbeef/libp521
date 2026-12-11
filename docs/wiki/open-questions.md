---
title: Open questions
type: roadmap
updated: 2026-12-11
---

# What comes next?

## Field arithmetic

Can we prove that the nine-word loops preserve the [model](verification/overview.md)?
Start with the carry and borrow in `add`, then use that contract in
`sub` and `reduce`. For multiplication, relate the prefix of the
output array to the words emitted by `product`. Inversion also needs a
proof of the Fermat hypothesis for every nonzero input.

## Points and scalars

Keep coordinate and scalar reduction separate. On the [M4 Max](implementation/benchmarks.md),
one inversion costs about 534 multiplications. Which projective formulas
minimize the total cost, including the final conversion to affine coordinates?
Compare affine outputs with Go's P-521 implementation and include the
identity, opposite points, equal points and multiplication by n. Review
control flow and memory accesses on each target before handling secrets.

## Protocols

Settle framing, domain separation, scalar sampling and parity in the
[protocol notes](concepts/protocols.md). Publish deterministic transcripts
and rejection cases for each scheme. Start with Schnorr so the MuSig2
tests can use an independent verifier. Check that HD public and private
derivation agree across more than one generation.

[Overview](overview.md)
