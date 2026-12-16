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

These results apply to [draft 4](specs/packed.md). The security games
use an ideal source of random bytes with consistent answers to repeated
requests. Each game specifies which hash calls use that source.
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
for a bounded number of signing and hash queries. We still need a
runtime analysis for that solver. The reduction assumes an ideal XOF.
It gives no bound for replacing it with concrete SHAKE256.

For a fixed invalid batch, [`byte_bound`](../../lean/BatchMask.lean)
bounds the fraction of accepted coefficient draws that can hide the
error by $1/(n-1)$. This assumes independent uniform bytes after the
batch is fixed. It says nothing about the quality of a caller's reader.

### HD derivation

[`shared_tree`](../../lean-vcv/TreeExposure.lean) covers one master
with a uniform seed of 32 to 64 bytes. A requested path must begin with
a hardened child. Once that private child is exposed, either kind of
edge can follow. The bound charges for seed guesses, sampling and
discrete-log recovery. It does not cover arbitrary related-key exposures,
wallet metadata or a low-entropy seed.

### MuSig2

In the [forgery game](verification/vcvio.md#can-bob-sign-without-alice),
Bob can choose the other keys and interleave signing sessions. Alice's
release of a partial signature determines freshness. The [replay
bound](../../lean-vcv/MuSigRawLive.lean) concerns the aggregate key.
The [malicious-cosigner reduction](https://github.com/Roasbeef/libp521/issues/3)
still needs to do the following.

* Answer signing requests given only Alice's public key. The current
  experiment uses her secret.
* Account for the roster, key weights and nonce binding in the shared
  random oracle. Those hashes still use a fixed profile.
* Isolate Alice's scalar from the aggregate. If freshness refers to
  the ordered list, also bound [wins involving another list with the
  same aggregate key](../../lean-vcv/MuSigScope.lean).
* Include a public nonce released before the roster is chosen and
  model the permitted tweaks. The current game fixes the roster at
  nonce generation and uses an untweaked key. We have [label separation](../../lean-vcv/MuSigRawLive.lean)
  and the [tweaked signing equation](../../lean/PackedProofs.lean).
  Neither result proves unforgeability in these new sessions.

### Adaptor signatures

[`success_le_dlog`](../../lean-vcv/AdaptorPair.lean) covers a player
who produces a valid pre-signature and signature with a common packed
nonce for a random adaptor point. The player has no signing oracle.
[Adaptive requests for signatures and pre-signatures](verification/adaptor-security.md)
remain open. MuSig2 adaptor signing is unspecified.

### From the games to Go

The [Goose inventory](verification/coverage.md) lists the Go bodies
and their premises. We still need to connect the complete Go traces
to the security experiments. Array equality, slice conversions, SHAKE256
and caller I/O have explicit assumptions. The [reservation proofs](verification/coverage.md#musig2-reservations-and-additive-tweaks)
do not yet cover the first successful Go claim, concurrent claims or
all public wrappers. The proofs do not establish constant-time machine
code, secure erasure or protection against restoring old nonce state.

## Where does the time go?

On the [M4 Max](implementation/benchmarks.md), an inversion costs about
534 field multiplications. Compare a specialized doubling path and a
fixed-base table with the current bit loop. Measure affine outputs on
both arm64 and amd64. Review the compiled memory access patterns before
handling secrets.

[Overview](overview.md)
