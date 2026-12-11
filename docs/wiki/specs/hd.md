# HD derivation over P-521, draft 1

| Proposal | P521-HD |
|---|---|
| Status | Experimental local draft, unnumbered |
| Type | Specification |
| Version | 1 |
| Required profile | [libp521/v1 with SHAKE256](expansion.md) |

## Abstract

This experimental variant of [BIP 32](https://bips.dev/32/) uses
[the shared encodings](expansion.md). Each private node (d,c) has a
corresponding public node (dG,c). Both retain the same 64-byte chain
code c. The sign of the point matters. Negating a parent before adding
a tweak would generally produce a different child.

## Motivation

A wallet needs the same child public key whether it starts from a
private parent or its public counterpart. The 64 bytes produced by one
HMAC-SHA512 invocation cannot hold even a full-width P-521 scalar, let
alone an independent chain code. This proposal defines the derivation
function and leaves wallet export to a separate encoding decision.

## Specification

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

## Rationale

Split uses one length-bound expansion. The 98-byte prefix supplies a
wide integer for reduction, and the 64-byte suffix is carried forward
unchanged. Splitting a 64-byte digest in half as in BIP 32 would limit
the tweak to 256 bits. The [expansion rules](expansion.md) bound the
bias of the wider reduction assuming uniform input.

For a normal child both parties hash exactly the same compressed point.
If we took the even lift instead, a parent with odd y would contribute
−P on the public side while the private side added the tweak to d.
A zero tweak leaves the point unchanged but the derived chain code still
governs the next step. Returning an error at the requested index lets a
wallet record any decision to advance.

## Compatibility and security considerations

This tree has distinct roots, chain codes and derivation transcripts.
Do not read or write these nodes as BIP 32 xpub or xprv strings.
Keep normal child secrets private even when the parent is watch-only.
The normal tweak can be computed from the public node, so disclosure
of a child secret also exposes its parent secret. Use a hardened
boundary where this relationship is unacceptable.

## Open questions

* Should a future HKDF-SHA512 profile put the chain code in Extract
  salt or Expand info? Normal derivation must remain computable by a
  watch-only wallet. Both sides need identical framing and block order.
* How should an export identify the curve, profile, parent fingerprint,
  path and depth? How should a wallet record invalid indices?
* Should applications require a minimum seed entropy separately from
  the encoded length constraint?

## Reference implementation and tests

[bip32](../../../bip32/extendedkey.go) exposes the derivation tree.
[Spec.lean](../../../lean/Spec.lean) computes successful private paths.
[public_derivation](../../../lean/Group.lean) proves agreement given
the same tweak. It does not prove the Go transcript construction.
Replay the master, hardened and normal nodes with
`go test -run TestOracle .` and the [vector instructions](vectors.md).
