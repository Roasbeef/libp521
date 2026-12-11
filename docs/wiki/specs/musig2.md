# Two-round MuSig2 over P-521, draft 1

| Proposal | P521-MuSig2 |
|---|---|
| Status | Experimental local draft, unnumbered |
| Type | Specification |
| Version | 1 |
| Required profile | [libp521/v1 with SHAKE256](expansion.md) |

## Abstract

This experimental subset of [BIP 327](https://bips.dev/327/) uses
[the shared encodings](expansion.md) and produces an ordinary
[Schnorr signature](schnorr.md). It requires distinct keys, fixes the
message before round one, omits key tweaks and aborts on aggregate
infinity. These restrictions and transcript changes need independent
review. We make no claim that the BIP 327 security argument carries over.

## Motivation

A set of signers wants a single signature accepted by the same P-521
verifier as an individual signature. We agree on an ordered roster
before generating nonces. Binding the message at this point means
signers cannot publish nonce pairs before learning what they will sign.

## Specification

### Roster

Take two or more distinct compressed points Pᵢ in signer order. Compute
L = D(64,"musig/list",C(P₁) || ... || C(Pₘ)). The second signer has
coefficient one. Every other signer has coefficient
H("musig/weight",L,C(Pᵢ)). Reject zero coefficients. Compute Q = Σ aᵢPᵢ.
Reject infinity. If Q has odd y, negate Q and every coefficient. Use the
adjusted coefficients below. Each signer verifies that its own dᵢG is
the point at its index.

### Round one

Each invocation requires 32 fresh unpredictable bytes fᵢ. Never reuse
this input with the same key. For j in {1,2}, compute

    kᵢⱼ = H(tagⱼ,fᵢ,S(dᵢ),C(Pᵢ),L,X(Q),message)
    Rᵢⱼ = kᵢⱼ G

The tags are "musig/nonce1" and "musig/nonce2". Abort on zero. Publish
C(Rᵢ₁) || C(Rᵢ₂). Keep both scalars private. The Go caller supplies the
freshness input. The single-use closure prevents a second call on the
same state. It cannot prevent a caller from recreating the same state
with repeated randomness.

### Round two

Consume the nonce state before validating the roster of nonce pairs.
Reject the wrong count, malformed points or a substituted local pair.
Compute U = Σ Rᵢ₁ and V = Σ Rᵢ₂. Reject infinity for either sum.

    b = H("musig/binding",C(U),C(V),X(Q),message)
    T = U + bV

Reject infinite T. Let h be 1 if T has even y and -1 otherwise.
Set R = hT and e = H("schnorr/challenge",X(R),X(Q),message).
Each signer returns S(zᵢ) only after checking the following equation.

    zᵢ = h(kᵢ₁ + b kᵢ₂) + e aᵢ dᵢ   mod n
    zᵢ G = h(Rᵢ₁ + b Rᵢ₂) + e aᵢ Pᵢ

The aggregator checks all shares in order and verifies X(R) || S(Σ zᵢ mod n)
under X(Q) before returning the signature.

[Go](../../../internal/curve/musig.go) · [Lean two-party oracle](../../../lean/Spec.lean) ·
[Vectors](vectors.md)

### Registration and failure

A nonce pair occupies 134 bytes and a share occupies 66. Parse each
point and scalar using the shared canonical decoders. Reject duplicate
nonce pairs, missing participants and extra contributions. Match each
share to its signer and nonce pair. Abort if any verification equation
fails. Never return an aggregate from a subset of the roster.

The [Go session](../../../schnorr/musig2/session.go) accepts a 32-byte
message. It registers peers in roster order, skipping the local signer.
The underlying equations admit arbitrary byte strings. A caller with a
different message length must agree on a digest outside the Go session.
The first Sign attempt consumes the pair even on message mismatch.
Registration errors before signing do not themselves call Sign.

## Rationale

Hashing compressed keys preserves parity until after aggregation.
Changing the order changes L and can change which signer receives unit
weight. The optional Go sort orders compressed encodings lexicographically
before computing L. All participants must agree on that order.

Both nonce scalars use the same fresh input with different tags. The
binding coefficient commits to both aggregate commitments, the aggregate
key and the message. Every participant uses the same sign h. Summing
the share equations gives the verification equation of P521-Schnorr.
A separate challenge format here would break that property.

## Compatibility and security considerations

This format cannot exchange keys, nonces or shares with BIP 327.
It excludes repeated signer keys, key tweaks and infinite aggregate
commitments. The Go session shares its consumption state across copies.
Serialize session access. That state cannot survive a restored process
snapshot or make a repeated random stream safe. Discard the session on
abort and start a new one with fresh randomness.

## Open questions

* How should a hardware signer persist nonce consumption across crashes,
  backups and concurrent requests?
* Should an application commit to the sorted roster or preserve an
  externally specified order? Which layer authenticates peer positions?
* Should a future profile use HKDF-SHA512 for secret nonces while
  retaining SHAKE256 for list hashes, weights and binding coefficients?
  How should that choice enter the shared Schnorr challenge?
* Which restrictions can be relaxed with a separate security analysis,
  particularly tweaks and the handling of aggregate infinity?

## Reference implementation and tests

[Context](../../../schnorr/musig2/context.go) checks the roster.
[aggregate_verified](../../../lean/Coordinates.lean) combines any list of
valid share equations given adjusted nonces and keys. It leaves generation,
message binding and single use to separate proofs. Run
`go test -run 'TestSessionVectors|TestThreeSigners' .` for the
[two-party transcript](vectors.md) and three-party state transitions.
