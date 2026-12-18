# BIP-style proposals for P-521

> Start with the [packed profile](../specs/packed.md) for the current Go defaults. The individual drafts below describe version 1.

These local drafts follow the [BIP process guide](https://bips.dev/3/)
for their technical sections. None has an assigned BIP number or
proposes a consensus activation. Each records the rationale for its
choices and questions for review.

The [expansion draft](../specs/expansion.md) defines a common interface
and the first profile. A 512-bit digest can't cover the full range of
P-521 scalars. The original profile reduced 98 bytes modulo $n$.
[Draft 5](../specs/packed.md#why-66-bytes) takes advantage of how
close $n$ is to $2^{521}$ and reduces all 528 bits of a 66-byte draw. The choice
between SHAKE256, HKDF-SHA512 and other primitives remains open.

1. [X-only Schnorr](../specs/schnorr.md) defines the verifier shared by both signing schemes.
2. [HD derivation](../specs/hd.md) retains the sign of each parent key.
3. [MuSig2](../specs/musig2.md) fixes the roster before round one and supports nonce preprocessing before the message is known.
4. [Adaptor signatures](../specs/adaptor.md) pre-sign under a payment point and complete to an ordinary Schnorr signature. Its [security notes](../verification/adaptor-security.md) are a work in progress.

These are experimental adaptations. Bitcoin's current BIP formats
aren't interchangeable with them. Start with the [Lean vectors](../specs/vectors.md)
to compare a second implementation.

[Overview](../overview.md)
