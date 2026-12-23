---
title: Overview
type: overview
updated: 2026-12-15
sources: [docs/wiki/sources/references.md]
---

# libp521

> Start with [Waystone signing](specs/waystone.md) for this branch.
> Wallets still use [draft 6](specs/hd.md). See [proof status](specs/waystone.md#which-proofs-need-to-change)
> before applying earlier signing results to this branch.

What changes when we move Bitcoin's elliptic curve operations to
[secp521r1](curves/secp521r1.md)? Start with a public key. Its x coordinate
takes 66 bytes. The top seven bits have to be zero. Even then, one value
doesn't fit the field. Accepting that value and reducing it to zero would
give zero two encodings.

The same width comes up again when we derive a private key. Here we need
a scalar, and the upper bound changes. The [protocol notes](concepts/protocols.md)
walk through how that distinction affects Schnorr, HD wallets and MuSig2.

We follow the [Finney wiki](https://github.com/Roasbeef/finneycurves/tree/main/docs/wiki)
in keeping the derivation, code and proof obligations together. The
[references](sources/references.md) distinguish the proposed Bitcoin use
from the existing standards.

Follow [one field product](implementation/field.md) into [projective addition](implementation/points.md)
and then [check the proof obligations](verification/overview.md).
The [VCVio walkthrough](verification/vcvio.md) shows how the three
protocols use a random oracle and what each security game proves.
[Follow a MuSig2 forgery](verification/musig2-security.md) from an
aggregate key to the individual signer and see why simulating the
honest signer is a separate step.
[Security proof gaps](open-questions.md#security-proof-gaps) lists the
remaining assumptions and missing reductions by protocol.

The [benchmarks](implementation/benchmarks.md) record the baseline.
[Open questions](open-questions.md) track the work from field arithmetic
through the three protocols.

[BIP-style proposals](concepts/protocols.md) · [Go package guide](implementation/packages.md)

[Checking a batch of Schnorr signatures](implementation/batch.md) ·
[Adaptor signatures](specs/adaptor.md)
