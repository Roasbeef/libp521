# What remains open?

## Which expansion profile should we standardize?

Compare [SHAKE256 and HKDF-SHA512](specs/expansion.md) for each purpose.
The current profile generates reproducible vectors. A final choice needs
review of the key derivation assumptions, domain separation, implementation
costs and wallet interoperability. The HD draft proposes a binary envelope. Its fingerprint
size and text encoding remain open. The MuSig2 draft still needs a nonce lifecycle suitable for
wallets that can crash or restore state.

## Should a P2MR script preserve parity?

The [Schnorr draft](specs/schnorr.md#do-we-still-want-x-only-keys-and-nonces)
compares the cost of revealing a compressed key with the cost of
normalizing secrets and nonces. P-521 also has room for a parity bit
in 66 bytes. The [MuSig2 draft](specs/musig2.md#should-the-aggregate-preserve-parity)
traces the impact on each signer and the shared challenge.

## Are adaptor signatures secure?

The [adaptor draft](specs/adaptor.md) checks its completion and
extraction identities in Lean, but its unforgeability and witness
extractability are open. The [security notes](verification/adaptor-security.md)
list the missing steps. MuSig2 adaptor signing is not specified.

## What do the proofs cover?

See the [proof inventory](verification/overview.md). A proof about an
arithmetic recurrence doesn't establish that a Go loop implements it.
The carry and borrow loops, array bounds, group formulas and protocol
state still need refinement proofs. The proofs don't establish a
security reduction or constant-time execution.

## Where does the time go?

On the [M4 Max](implementation/benchmarks.md), an inversion costs about
534 field multiplications. Compare a specialized doubling path and a
fixed-base table with the current bit loop. Measure affine outputs on
both arm64 and amd64. Review the compiled memory access patterns before
handling secrets.

[Overview](overview.md)
