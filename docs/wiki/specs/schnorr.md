# X-only Schnorr over P-521, draft 1

This experimental variant of [BIP 340](https://bips.dev/340/) uses
[the shared encoding and expansion rules](expansion.md). A public key is
X(P). A signature is X(R) || S(z), 132 bytes. Messages are arbitrary byte
strings. In the following equations scalar operations are modulo n.

## Signing

Start with a nonzero secret d and 32 auxiliary bytes. Compute P = dG.
If P has odd y, replace d by -d and P by -P. Mask the normalized secret
before deriving the nonce.

    t = S(d) XOR D(66,"schnorr/aux",aux)
    k = H("schnorr/nonce",t,X(P),message)

Reject k = 0. Set R = kG. If R has odd y, negate k and R. Compute

    e = H("schnorr/challenge",X(R),X(P),message)
    z = k + e*d

Check the signature with the verifier before returning it.

## Verification

Lift the public x coordinate to the point P with even y. Reject a failed
lift. Parse r and z canonically and compute e as above using r for X(R).
Compute Q = zG - eP. Accept exactly when Q is finite, y(Q) is even,
and X(Q) = r. A zero response is permitted.

[Go](../../../internal/curve/schnorr.go) · [Lean schnorr and response](../../../lean/Spec.lean) ·
[Vectors](vectors.md)
