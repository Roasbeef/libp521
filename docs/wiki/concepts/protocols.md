# Bitcoin protocols over P-521

The [expansion draft](../specs/expansion.md) defines a common interface
and the first profile. A 512-bit digest can't cover the full range of
P-521 scalars. We request 98 bytes and reduce modulo n. The choice
between SHAKE256, HKDF-SHA512 and other primitives remains open.

1. [X-only Schnorr](../specs/schnorr.md) defines the verifier shared by both signing schemes.
2. [HD derivation](../specs/hd.md) retains the sign of each parent key.
3. [MuSig2](../specs/musig2.md) binds the roster and message before round one.

These are experimental adaptations. Bitcoin's current BIP formats
aren't interchangeable with them. Start with the [Lean vectors](../specs/vectors.md)
to compare a second implementation.

[Overview](../overview.md)
