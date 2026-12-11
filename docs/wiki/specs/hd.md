# HD derivation over P-521, draft 1

This experimental variant of [BIP 32](https://bips.dev/32/) uses
[the shared encodings](expansion.md). Each private node (d,c) has a
corresponding public node (dG,c). Both retain the same 64-byte chain
code c. The sign of the point matters. Negating a parent before adding
a tweak would generally produce a different child.

Define Split(t,...) by taking D(162,t,...). Interpret the first 98 bytes
as a big-endian integer modulo n. Return that scalar and the final 64 bytes.

| Operation | Split inputs in order |
|---|---|
| Master | `"hd/master", seed` |
| Normal child | `"hd/normal", c, C(dG), U32(i)` |
| Hardened child | `"hd/hardened", c, S(d), U32(i)` |

A seed contains 32 to 64 bytes. Master derivation returns the split
directly. Reject a zero master secret. Indices below 2³¹ select normal
children. Indices from 2³¹ through 2³² - 1 select hardened children,
which require the private parent. Encode the full index, including its
high bit.

For a child split (t,c′), private derivation returns ((d+t) mod n,c′).
Normal public derivation returns (P+tG,c′). Reject a zero child secret
or infinite child point at that exact index. The tweak itself may be zero.
The draft covers derivation only. Version bytes, metadata and wallet
export formats remain open.

[Go](../../../internal/curve/hd.go) · [Lean split and child](../../../lean/Spec.lean) ·
[Vectors](vectors.md)
