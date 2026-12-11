# X-only Schnorr over P-521, draft 1

| Proposal | P521-Schnorr |
|---|---|
| Status | Experimental local draft, unnumbered |
| Type | Specification |
| Version | 1 |
| Required profile | [libp521/v1 with SHAKE256](expansion.md) |

## Abstract

This experimental variant of [BIP 340](https://bips.dev/340/) uses
[the shared encoding and expansion rules](expansion.md). A public key is
X(P). A signature is X(R) || S(z), 132 bytes. Messages are arbitrary byte
strings. In the following equations scalar operations are modulo n.

## Motivation

A verifier needs one byte-level rule for both single-party and aggregate
signatures. We retain the even-y convention and the equation zG = R + eP.
The curve, scalar width and transcript change together. The same message
bytes must reach both the nonce and challenge calculations.

## Specification

### Signing

Start with a nonzero secret d and 32 auxiliary bytes. Compute P = dG.
If P has odd y, replace d by -d and P by -P. Mask the normalized secret
before deriving the nonce.

    t = S(d) XOR D(66,"schnorr/aux",aux)
    k = H("schnorr/nonce",t,X(P),message)

Reject k = 0. Set R = kG. If R has odd y, negate k and R. Compute

    e = H("schnorr/challenge",X(R),X(P),message)
    z = k + e*d

Check the signature with the verifier before returning it.

### Verification

Lift the public x coordinate to the point P with even y. Reject a failed
lift. Parse r and z canonically and compute e as above using r for X(R).
Compute Q = zG - eP. Accept exactly when Q is finite, y(Q) is even,
and X(Q) = r. A zero response is permitted.

[Go](../../../internal/curve/schnorr.go) · [Lean schnorr and response](../../../lean/Spec.lean) ·
[Vectors](vectors.md)

## Rationale

Negating d when P has odd y preserves its x coordinate and gives both
sides the same representative. The second normalization does the same
for R. The challenge includes the public key so a change of key changes
the challenge transcript. It also commits to the exact message length
through the shared framing.

D produces a 66-byte mask for the secret encoding. H produces a 98-byte
integer before reduction for both the nonce and challenge. A single
SHA512 digest would leave part of the scalar range unreachable. The mask
is never decoded as a scalar. The verifier checks r against p and z
against n, which differ even though both encodings occupy 66 bytes.

## Compatibility and security considerations

A BIP 340 signature is not valid input to this format. This proposal
specifies no Bitcoin script version, signature hash or activation rule.
Applications must agree on message construction. The Go signer defaults
to 32 zero auxiliary bytes and accepts a caller-supplied auxiliary value.
Never use that input as a raw nonce. A failed self-check releases no
signature. The group equation alone gives no side-channel guarantee.

## Open questions

* Should deployments require fresh auxiliary randomness or retain the
  deterministic default for reproducible signing?
* Should public challenges use SHAKE256 even if secret nonce derivation
  moves to HKDF-SHA512? A mixed profile needs a new identifier, explicit
  Extract and Expand inputs, and matching MuSig2 vectors.
* Which application layer should supply a transaction digest and domain?

## Reference implementation and tests

[schnorr](../../../schnorr/signature.go) exposes signing and verification.
[normalize_key and schnorr_response](../../../lean/Group.lean) establish
the group identities. [lift_recovers](../../../lean/Coordinates.lean)
checks parity recovery for a valid point. These statements assume the
inputs to the equations. Replay the [vectors](vectors.md) and run
`go test -run TestOracle .` to check the public signature bytes.
