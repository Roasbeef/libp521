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

## Security proof gaps

These results apply to [draft 4](specs/packed.md). The [primitive boundary](verification/vcvio.md#where-does-shake256-enter)
depends on the game. A fixed expansion function and a table of random
answers make different assumptions.
The [walkthrough](verification/vcvio.md#packed-points) shows how to
run the statements in Lean.

| Area | Open work |
|---|---|
| [Schnorr and batches](#schnorr-and-batch-verification) | [#6. SHAKE256 assumptions and the cost of the reduction](https://github.com/Roasbeef/libp521/issues/6) |
| [HD derivation](#hd-derivation) | [#5. Arbitrary related-key trees](https://github.com/Roasbeef/libp521/issues/5) |
| [MuSig2](#musig2) | [#3. Unforgeability against malicious cosigners](https://github.com/Roasbeef/libp521/issues/3) |
| [Adaptor signatures](#adaptor-signatures) | [#8. Implementation and security model](https://github.com/Roasbeef/libp521/issues/8) |
| [Go implementation](#from-the-games-to-go) | [#4. Remaining assumptions in the Go proofs](https://github.com/Roasbeef/libp521/issues/4) |

### Schnorr and batch verification

[`wire_euf_cma`](../../lean-vcv/SchnorrEnd.lean) turns a successful
fresh-message forgery into a discrete-log solver with a quantified loss
for a bounded number of signing and hash queries. We now count
[prefix reads and mask candidates](verification/vcvio.md#what-does-the-schnorr-solver-spend).
Full runtime and an argument for concrete SHAKE256 remain open.

For a fixed invalid batch, [`byte_bound`](../../lean/BatchMask.lean)
bounds the fraction of accepted coefficient draws that can hide the
error by $1/(n-1)$. This assumes independent uniform bytes after the
batch is fixed. It says nothing about the quality of a caller's reader.

### HD derivation

[`related_tree`](../../lean-vcv/RelatedTree.lean) allows watch-only
derivation from related public keys alongside private exposures below a
hardened first step. The master seed is uniform over a fixed length of
32 to 64 bytes. A [public consistency check](../../lean-vcv/NormalExposure.lean)
distinguishes an independently sampled private child on a normal path.
The game leaves out private paths with a normal prefix, multiple masters,
wallet metadata and weak seeds.

### MuSig2

Bob can [choose keys and tweaks after seeing a nonce pair](verification/vcvio.md#what-if-alice-publishes-first).
The [algebraic group model](verification/musig2-security.md#what-if-bob-uses-both-points-alice-published)
lets Bob use those points in representations of his keys and nonce.
The [live trial comparison](verification/musig2-security.md#how-much-does-the-comparison-cost)
uses a shared cache, actual reservation moves and adaptive raw probes.
It bounds seed collisions, private-address hits and dependence for
covered query histories. [`coupled_bound`](../../lean-vcv/MuSigAGMTransfer.lean)
still charges three events. To finish [#3](https://github.com/Roasbeef/libp521/issues/3)
we need to

* bound `outside` by covering adaptive roster and challenge choices,
  early probes and conflicting weights at a repeated binding address.
  The [finite-family theorem](../../lean-vcv/MuSigAGMFamily.lean) needs
  schedules that induce the same completed ideal view,
* bound `mismatch` by constructing a coupling from an online shared
  random oracle to the scheduled cache. Preserve the peer replies
  and signing inputs along the actual path, including the nonce pairs
  seen before choosing the roster. We can [realize the scheduled replies](../../lean-vcv/MuSigAGMStream.lean)
  with one stream. Its independence from the key and seeds remains open,
* rule out `missing` for the intended algebraic player class. The
  [declaration check](../../lean-vcv/MuSigAGMDeclared.lean) covers
  peer and final verifier reads. Specify how it extends to internal
  signer reads and the other nonce modes,
* bound the solver's runtime and specify the one-more discrete log
  assumption for its challenge distribution, and
* settle [ordered-list versus aggregate freshness](../../lean-vcv/MuSigScope.lean).

The [earlier replay proof](verification/musig2-security.md#can-we-simulate-four-histories)
uses separate nonce pools across weight settings. That route still
needs a coupling across forks and a bound on the cost of changing weights.

### Adaptor signatures

[`success_le_dlog`](../../lean-vcv/AdaptorAdaptive.lean) covers a
fresh challenge and adaptive signing and pre-signing requests before
and after it. A win requires the issued nonce. The [different-nonce
case](verification/adaptor-security.md#what-if-the-player-can-request-signatures)
and pre-signature unforgeability remain open. MuSig2 adaptor signing
is unspecified.

### From the games to Go

The [Goose inventory](verification/coverage.md) lists the Go bodies
and their premises. The [reservation proofs](verification/coverage.md#musig2-reservations-and-additive-tweaks)
cover generation, first use, competing claims and option handling.
The reserved `NewSession` path and the `NewContext` tweak loop still
need composition. Array equality, slice conversions, SHAKE256 and caller
I/O remain explicit assumptions. Connecting complete Go traces to the
games, constant-time machine code, secure erasure and protection against
restoring old nonce state are outside these results.

## Where does the time go?

On the [M4 Max](implementation/benchmarks.md), an inversion costs about
534 field multiplications. Compare a specialized doubling path and a
fixed-base table with the current bit loop. Measure affine outputs on
both arm64 and amd64. Review the compiled memory access patterns before
handling secrets.

[Overview](overview.md)
