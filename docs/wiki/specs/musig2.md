# Two-round MuSig2 over P-521, draft 1

This experimental subset of [BIP 327](https://bips.dev/327/) uses
[the shared encodings](expansion.md) and produces an ordinary
[Schnorr signature](schnorr.md). It requires distinct keys, fixes the
message before round one, omits key tweaks and aborts on aggregate
infinity. These restrictions and transcript changes need independent
review. We make no claim that the BIP 327 security argument carries over.

## Roster

Take two or more distinct compressed points Pᵢ in signer order. Compute
L = D(64,"musig/list",C(P₁) || ... || C(Pₘ)). The second signer has
coefficient one. Every other signer has coefficient
H("musig/weight",L,C(Pᵢ)). Reject zero coefficients. Compute Q = Σ aᵢPᵢ.
Reject infinity. If Q has odd y, negate Q and every coefficient. Use the
adjusted coefficients below. Each signer verifies that its own dᵢG is
the point at its index.

## Round one

Each invocation requires 32 fresh unpredictable bytes fᵢ. Never reuse
this input with the same key. For j in {1,2}, compute

    kᵢⱼ = H(tagⱼ,fᵢ,S(dᵢ),C(Pᵢ),L,X(Q),message)
    Rᵢⱼ = kᵢⱼ G

The tags are "musig/nonce1" and "musig/nonce2". Abort on zero. Publish
C(Rᵢ₁) || C(Rᵢ₂). Keep both scalars private. The Go caller supplies the
freshness input. The single-use closure prevents a second call on the
same state. It cannot prevent a caller from recreating the same state
with repeated randomness.

## Round two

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
