# libp521

We're building a fixed-limb Go implementation of
[secp521r1](docs/wiki/curves/secp521r1.md) with Lean 4 proofs. The
library implements [Schnorr](docs/wiki/specs/schnorr.md),
[HD derivation](docs/wiki/specs/hd.md) and [MuSig2](docs/wiki/specs/musig2.md).
The Go library has no external dependencies and doesn't use `math/big`.

**Experimental. Don't use real keys.** The protocol drafts have their
own transcripts and encodings. They aren't compatible with Bitcoin's
existing keys or signatures. Timing behavior and end-to-end correctness remain unverified.

Start with the [wiki](docs/wiki/overview.md). Follow a
[field product](docs/wiki/implementation/field.md) into
[projective addition](docs/wiki/implementation/points.md), or compare
[the affine benchmarks](docs/wiki/implementation/benchmarks.md) with
Go's standard library. To verify several signatures at once, see the
[Schnorr batch guide](docs/wiki/implementation/batch.md).
The [VCVio walkthrough](docs/wiki/verification/vcvio.md) follows a
Schnorr forgery attempt, a hardened child exposure and a MuSig2
session through the ideal-oracle security proofs. The
[Schnorr reduction](lean-vcv/SchnorrEnd.lean) bounds the success of a
forger with bounded signing and XOF queries in terms of the probability
of solving a P-521 discrete logarithm. The
[MuSig2 nonce game](lean-vcv/MuSigReplay.lean) replays an adaptive
session history against one fixed table. The [support proof](docs/wiki/verification/vcvio.md#does-every-replay-occur-in-the-game)
shows when the game can produce the exact pair and local share
from a Go session trace. The
[handle history](docs/wiki/verification/vcvio.md#which-session-produced-this-share)
links each successful local share to the pair issued for its session.
The [public transcript proof](lean-vcv/MuSigSession.lean) follows a selected signer
from a successful session trace to the share equation used in the
[three-transcript reduction](lean-vcv/MuSigTranscript.lean). The
[HD experiment](lean-vcv/TreeExposure.lean) follows paths that start
with a hardened child of one master. Try [two paths with a shared
prefix](docs/wiki/verification/vcvio.md#which-reads-count-as-seed-guesses)
or [prove a MuSig2 retry fails](docs/wiki/verification/vcvio.md#can-a-retry-produce-a-share)
in Lean.

## Proposed Bitcoin protocols

These local BIP-style drafts are unnumbered. Each records its design
decisions, unresolved questions, executable examples and proof limits.

| Draft | Starting point | Main decision |
|---|---|---|
| [P521-HD](docs/wiki/specs/hd.md) | BIP 32 | Split 162 bytes into a wide tweak input and a chain code. Preserve parent parity. |
| [P521-Schnorr](docs/wiki/specs/schnorr.md) | BIP 340 | Use even lifts, 66-byte public keys and 132-byte signatures. |
| [P521-MuSig2](docs/wiki/specs/musig2.md) | BIP 327 | Fix the roster, exchange nonces and bind the message at NonceGen or Sign. |

One signature and one x-only verification key total 198 bytes for
both Schnorr and MuSig2. Carrying the 67-byte compressed key instead
would bring the total to 199 bytes, before script or witness framing.

Each proposal includes the curve constants, SHAKE256 expansion,
typeset algorithms and [executable Lean](lean/Drafts.lean). Each draft
ends with expandable proofs of the main identities. The
[Schnorr](docs/wiki/specs/schnorr.md#do-we-still-want-x-only-keys-and-nonces)
and [MuSig2](docs/wiki/specs/musig2.md#should-the-aggregate-preserve-parity)
drafts ask whether a P2MR leaf should preserve point parity. The current
profile still uses x-only verification keys. [P521-HD](docs/wiki/specs/hd.md)
also describes a provisional binary envelope. The [bip32 implementation](bip32/extendedkey.go)
keeps splitting, master generation, neutering and derivation in one file.
Export is currently illustrated by the [HD vectors](testdata/hd.txt).

The [shared profile](docs/wiki/specs/expansion.md) specifies the exact
SHAKE256 transcripts and the questions a future HKDF-SHA512 profile
would have to resolve.

## Performance target

We aim to beat Go's `elliptic.P521()` on affine addition, doubling,
fixed-base and variable-base multiplication. Run `./bench/compare.sh`
for five interleaved samples and a separate btcec secp256k1 comparison.
[Measurements and methodology](docs/wiki/implementation/benchmarks.md)
track the gap. In the [M4 Max run](docs/wiki/implementation/benchmarks.md#affine-comparison-at-9625650),
fixed-base multiplication took 10.3% less time than Go P-521 and
variable-base multiplication took 12.4% more. The [point operations](docs/wiki/implementation/points.md)
use four-bit windows for arbitrary points and a precomputed signed
five-bit table for G. The table occupies about 360 KiB and is built at
package initialization. The isolated benchmark module requires Go
1.26.10 or later.

## Packages

The [key API](keys.go) and the [bip32](bip32), [schnorr](schnorr)
and [schnorr/musig2](schnorr/musig2) packages share
[internal/curve](internal/curve). Callers provide a cryptographic
random reader for key generation, each MuSig2 session and batches of
two or more Schnorr signatures.
See the [package guide](docs/wiki/implementation/packages.md) for
the signing sequence and the differences from btcec.

## Replay

```sh
(cd internal/curve && go run gen.go -check)
go test ./...
go vet ./...
go test -race -tags stdlib ./...
./lean/check.sh
(cd lean && lake build Proofs)
```

The optional `stdlib` tag compares the group operations with Go's
`elliptic.P521()`. The [vector checks](docs/wiki/specs/vectors.md)
use a separate Lean implementation. See [verification](docs/wiki/verification/overview.md)
for mathlib setup and the pinned Goose replay. The
[Go proof inventory](docs/wiki/verification/coverage.md) maps each
named library function to its translation status and available theorem.
For a worked example, follow [field addition](docs/wiki/implementation/field.md#following-one-addition-through-goose)
from the generated Go through the carry and borrow proofs. The
[scalar multiplication proof](lean-goose/ScalarMul.lean) follows
the Go loop that multiplies two scalars modulo the group order.
For field elements, the [inversion proof](lean-goose/Inverse.lean)
composes the generated multiplication and squaring methods to compute
$x^{p-2} \bmod p$ across the full addition chain.
The [point proofs](docs/wiki/implementation/points.md#from-go-coordinates-to-a-group-operation)
connect the translated addition and doubling formulas to the P-521 group
through a shared model of the three output coordinates. The
[variable-base multiplication proof](lean-goose/PointMul.lean)
uses both operations to build the table and process all 521 bits.
The [fixed-base loop](lean-goose/MulBase.lean) returns coordinates
representing $kG$ for a 521-bit scalar. The [curve initializer proof](lean-goose/Initialize.lean)
establishes the immutable table that the loop reads. The
[key package initializers](lean-goose/KeyInit.lean) carry that table
through the root, BIP32 and Schnorr packages. The [MuSig2 initializer](lean-goose/SessionInit.lean)
uses the same table. All five proofs assume
the external SHA-3 package initialization contract.

The [field decoding model](lean-goose/DecodeValue.lean) proves that
the nine limbs preserve the input integer and that the range checks
accept exactly the integers below $p$. The [Go loop proof](lean-goose/DecodeLoop.lean)
and [scalar parsing and addition proofs](lean-goose/ParseScalar.lean)
still depend on the Go semantics of nine-word array equality.

The [point lifting proof](lean-goose/Lift.lean) uses the same equality
assumption. Its [group theorem](lean/PointBridge.lean) characterizes
which x coordinates and parity bits yield a finite P-521 point.
The [internal public key proof](lean-goose/PublicKey.lean) follows a
66-byte input through scalar parsing, fixed-base multiplication and
[compressed encoding](lean-goose/Compressed.lean). It also assumes
Go equality for scalar arrays and starts with the initialized table.

The [key method proofs](lean-goose/KeyMethods.lean) follow
`PrivateKey.PubKey` into the curve package and cover public key and
signature equality. Those comparisons and the [HD key type check](lean-goose/NodeKind.lean)
still assume Go equality for fixed-size byte arrays.
The [HD constructor proof](lean-goose/PrivateNode.lean) covers the
zero scalar error and the layout of a private node. For `NewMaster`,
this file also proves the two seed length errors.

The [framing proof](lean-goose/Frame.lean) connects the Go length prefix
and payload to one field in the [Lean transcript](lean/Spec.lean).
The [expansion proof](lean-goose/Expand.lean) follows the header and
every field through the Go loop. Its result depends on the supplied
primitive producing the specified bytes and length. The
[MuSig2 message copy](lean-goose/BindMessage.lean) preserves the
caller’s input and replaces only the group’s message slice.

The signing proofs cover [Schnorr key normalization](lean-goose/EvenKey.lean),
[MuSig2 response arithmetic](lean-goose/Partial.lean) and
[signature encoding](lean-goose/Signature.lean). The MuSig2 proof
takes the session coefficients and parity bit as inputs. The
[round proof](lean-goose/SigningRound.lean) derives those inputs
from the nonce pairs and message for an existing group.

The [key-generation proof](lean-goose/NewPrivateKey.lean) follows
one 66-byte read, masks the first byte and checks the scalar range.
The [Schnorr signing proof](lean-goose/Sign.lean) follows the XOR
loop, nonce derivation, response and final verification. The
[response theorem](lean/Response.lean) proves that the verifier
accepts the two encoded halves for a valid secret and nonzero nonce.
The [wire proof](lean-goose/SignWire.lean) relates the candidate bytes
to a [shared signing predicate](lean/SignTrace.lean). The
[exact result](lean/SignExact.lean) identifies successful output with
the executable Schnorr specification and characterizes signing errors.
The [draft proof](lean/DraftVerify.lean) connects those results to
`signChecked` and proves that `verify` agrees with the shared
predicate on all fixed-width inputs.
The [public wrapper](lean-goose/SignPublic.lean) handles an empty option
list and repeated `CustomNonce` options. The [public proofs](lean-goose/SchnorrResult.lean)
give the shared predicates directly for the returned signature bytes
and verification boolean. The reader, expansion, array
equality and slice conversion assumptions are listed in the
[proof inventory](docs/wiki/verification/coverage.md).

The [batch row proof](lean-goose/Prepare.lean) checks the response
bound and both even point lifts before deriving the challenge.
The [row equivalence proof](lean/BatchInput.lean) relates a prepared
equation to individual verification and shows why a failed lift
or out-of-range response rules out acceptance.
The [Go row proof](lean-goose/RowWire.lean) and the
[curve proof](lean/RowExact.lean) use the same
[preparation function](lean/RowModel.lean) for both outcomes.
The [bucket proof](lean-goose/MultiScalar.lean) follows the four-bit
digits through all 131 windows of the projective sum. For terms
representing curve points with scalars below the order, the
[group proof](lean/BucketBridge.lean) identifies the result with
the sum of the scalar multiples. The
[weighted equation](lean/BatchEquation.lean) relates the final
cross products to the sum of weighted residuals for matching rows. The
[weighted check](lean-goose/WeightedRows.lean) relates the scalar
sum and both terms per row to the final coordinate comparison.
The [public batch proof](lean-goose/PublicBatch.lean) tracks the
reader state and handles invalid draws under separate item ownership.
For a completed set of draws the [Go proof](lean-goose/WeightWire.lean)
and the [curve proof](lean/WeightExact.lean) use a
[shared check](lean/WeightModel.lean) to connect the returned Boolean
to the weighted residual sum. The [draft comparison](lean/DraftBatch.lean)
uses the [input order and draw bytes](lean-goose/BatchOrder.lean)
from the Go result. For two or more items, the
[return proof](lean-goose/BatchReturn.lean) retains the bytes read
before each exit. The [draft result](lean/BatchOutcomeExact.lean)
distinguishes signature rejection from a sampling failure. A missing
key or signature is a Go input error that returns false with nil error.
The [draft case analysis](lean/BatchCases.lean)
covers empty and singleton batches, malformed equations and failed
coefficient sampling. Both builds check the [same transcript](lean/BatchDraws.lean).
[One failing signature](lean/BatchSingle.lean) forces rejection in
any position after successful parsing and sampling.
The [counting proof](lean/BatchBound.lean) bounds the fraction of
legal coefficient assignments that can accept a fixed invalid batch
by $1/(n-1)$. The [mask proof](lean/BatchMask.lean) extends this
bound to successful byte draws. The [draft verifier](lean/DraftCount.lean)
has exactly $128^k(n-1)^k$ successful draw tuples for $k+1$ prepared
items with at least one invalid signature. At most $1/(n-1)$ of those
tuples accept. Uniform independent sampling remains a caller assumption.

The [HD split](lean-goose/Split.lean) and [hash-to-scalar](lean-goose/HashScalar.lean)
proofs depend on the expansion callback and Go slice-to-array
conversion. The [verification inventory](docs/wiki/verification/coverage.md)
tracks this conversion separately from array equality.

The [key and signature parsers](lean-goose/ParseKeys.lean) reject
wrong lengths before reading any bytes. The remaining checks depend
on array equality and slice conversion. The [Schnorr challenge](lean-goose/Challenge.lean)
proof follows the nonce coordinate, public key and message through
the same hash-to-scalar contract.

The [internal Schnorr verification proof](lean-goose/Verify.lean)
tracks the Go decision under all three assumptions. The [shared acceptance
predicate](lean/PointModel.lean) connects the return value to the
[group equation](lean/PointBridge.lean). Verification requires a
finite $sG-eP$ with even $y$ and the exact 66-byte encoding of $x$. The [public verifier](lean-goose/VerifyPublic.lean)
selects the SHAKE256 profile and returns the internal decision for
non-nil inputs with a nonzero key tag.

The [master key proof](lean-goose/Master.lean) follows the seed through
expansion and splitting. The [constructor trace](lean-goose/MasterWire.lean)
covers bad seed lengths, a zero scalar and the returned node. The
[draft proof](lean/MasterExact.lean) matches those results and uses
the returned bytes as the root of a private path. The
[walk proof](lean/MasterWalk.lean) matches the executable draft on
mixed normal and hardened paths, including a failed constructor.
The [HD accessor proofs](lean-goose/NodePublic.lean)
cover neutering and extraction of both key types. The [child proofs](lean-goose/Derive.lean)
follow both normal and hardened derivation through the split, key
addition and rejection paths. For a valid parent and the same tweak,
the [point proof](lean/HDPoint.lean) shows that the public child
matches the compressed point of the private child. A zero private
child corresponds to infinity on the public path.
The [Derive call proofs](lean-goose/ChildCalls.lean) preserve the
parent. A hardened public request returns an error before expansion.
Other requests within the rules' domains produce a child trace.
The [width proofs](lean/HDWidth.lean)
show why a successful child can supply the next call's key and chain
code. They cover the SHAKE256 draft profile.
The [watch-only proof](lean/PublicAll.lean) compares the draft with
public derivation traces for any 67-byte parent, including a malformed
prefix or an x-coordinate that does not lift. It needs no parent secret.
The [account proof](lean/AccountPath.lean) starts from a successful
private path and compares a normal watch-only branch with deriving
the entire path privately and then neutering the result.
The [account key theorem](lean/AccountKey.lean) uses the compressed
bytes from the public-key helper and keeps the account chain code.
The [HD byte proofs](lean/HDBytes.lean) relate the split to
`Spec.child` for hardened children. For normal children the
[oracle proof](lean/OracleLoop.lean) establishes the same parent
encoding for the Jacobian and projective calculations. It also
checks the draft's `times` and `plus` for arbitrary curve points,
including infinity. The [draft decoder proof](lean/DraftLift.lean)
checks the 66-byte coordinate, square root and requested parity.
For both private paths, the [Go proof](lean-goose/HDWire.lean)
and the [model proof](lean/HDExact.lean) share a
[trace](lean/HDTrace.lean) of the parent input, split and child bytes.
For a normal index, the [public path](lean-goose/PublicWire.lean)
has a [matching result](lean/PublicExact.lean) for the compressed
child and chain code. The [path theorem](lean/HDPath.lean) extends
agreement to any list of normal indices, including failure at an
intermediate child. The [existence proof](lean/HDTotal.lean)
constructs both traces from a valid parent and the index list.
The [executable walks](lean/DraftHD.lean) also agree on the first
failing index. The [draft envelope proof](lean/Envelope.lean)
characterizes successful exports, recovers all five fields on import
and reproduces every accepted encoding byte for byte.
The Go package has no envelope codec.
Goose and mathlib check the implications
separately.
The [inventory](docs/wiki/verification/coverage.md)
tracks the SHAKE256, array equality and slice conversion assumptions.

Goose now [translates all 115 named library functions and methods](docs/wiki/verification/coverage.md).
The [context proofs](lean-goose/ContextKeys.lean) follow the local,
aggregate and ordered signer keys. The [share I/O proofs](lean-goose/PartialIO.lean)
check writer errors and short writes, and show that a failed decode
leaves the previous share intact under the caller I/O contracts.
The [MuSig2 session proofs](lean-goose/SessionRead.lean) cover peer
indexing, nonce counts and the final signature pointer. The
[nonce encoding proof](lean-goose/PublicNonce.lean) checks the two
67-byte commitments appear in order. The [registration proof](lean-goose/Register.lean)
checks both commitments, rejects a duplicate pair and updates the
next peer slot under the equality and conversion assumptions.
The [roster invariant](lean-goose/Roster.lean) shows that successful
registrations preserve earlier pairs and skip the local signer.
Each later peer slot stays empty until its turn. The
[pending session proof](lean-goose/PendingNonce.lean) follows the
original local commitments through publication and shows that signing
a conflicting message consumes a message-bound nonce pair.
The [share invariant](lean-goose/ShareRoster.lean) follows responses
in peer order. The [signing](lean-goose/SignRoster.lean) and
[collection](lean-goose/CollectRoster.lean) proofs retain read access
to the same public keys and coefficients across calls.
The [round proof](lean-goose/SigningRound.lean) follows both nonce
sums, the binding hash and the challenge under the expansion, equality
and slice conversion assumptions.
The [context constructor proof](lean-goose/NewContext.lean) checks
the optional sort, local signer lookup and group construction.
The [context resources](lean-goose/ContextRoster.lean) supply the
ordered keys and canonical coefficients. A successful
[session](lean-goose/OpenRound.lean) keeps the callback and original
message through [registration](lean-goose/PendingRegister.lean).
The [full round](lean-goose/PendingSign.lean) supplies the state for
signing and the nonce order for subsequent collection.
The [roster proof](lean-goose/Group.lean) follows duplicate rejection,
the ordered list digest and signed weights through key aggregation.
The [partial signature check](lean-goose/CheckPartial.lean) covers
invalid point encodings and the projective verification equation for
an in-range signer with canonical scalars and a parity bit. It assumes
field equality and 66-byte slice conversion. Given matching key and
nonce points, the [share proof](lean/ShareCheck.lean) shows why
the signer’s response satisfies the partial verification equation.
The [callback proof](lean-goose/FinishWire.lean) follows the local
key and both nonce commitments through compression. For a matching
message or a preprocessed nonce and a successful round,
[the curve proof](lean/FinishExact.lean) rules out failure of the
local share check under the scalar bounds.
A [checked share](lean-goose/ShareWire.lean) supplies three successful
point parses. The [decoding proof](lean/ShareExact.lean) derives
the group equation from those parses and the cross products.
The [draft proof](lean/DraftShare.lean) relates `checkShare` to the
same projective equation for matching signer slots. It also identifies
the bytes returned by the draft's `combine`.
The [combination proof](lean-goose/Combine.lean) follows each
share through parsing, verification and addition, then checks
the final Schnorr verification on the serialized sum. For a common
challenge and matching aggregate points, the [group proof](lean/AggregateCheck.lean)
shows that checked shares yield an accepted Schnorr signature.
The [round acceptance theorem](lean/KeySum.lean) derives those
aggregate points from the participants and checks the two compressed
nonce sums used in the binding hash.
[Checked Go shares](lean-goose/CheckedRound.lean) supply the
[round inputs](lean/RoundModel.lean) for a separate
[acceptance proof](lean/RoundExact.lean) that starts before the
final Schnorr check. With a matching roster and distinct nonce
pairs, the [draft round proof](lean/DraftRound.lean) derives the
same signature from re-encoded points and shares.
The [roster proof](lean/DraftRoster.lean) reconstructs the aggregate
key and signed weights from the checked round when the original
coefficients follow the draft and the keys pass admission.
The [input proof](lean-goose/OriginalRound.lean) follows each Go
slice by index. For a checked round with at least two signers,
distinct keys and distinct nonce pairs, the [draft](lean/DraftInputs.lean)
produces the same signature from those bytes.
The [nonce generation proof](lean-goose/StartWire.lean) follows both
message modes. The [draft](lean/DraftStart.lean) recovers the same
nonce pair or rejects a zero scalar for a matched signer.
The [local signing proof](lean/DraftAttempt.lean) matches the draft
response to a callback trace with the same secrets and round values.
It also characterizes signing failure after successful draft setup.
For a checked round with matching start and finish traces, the
[slot proof](lean/SessionRound.lean) identifies the callback output
with the response bytes at the local signer's index.
The [admission proof](lean-goose/Admission.lean) derives both
distinctness checks from the group and full nonce roster. The
[two-signer oracle proof](lean/PairOracle.lean) checks the combined
signature in both nonce modes under its scalar bounds.
The [vector replay](lean/PairRecords.lean) checks all six records
against the executable draft for inputs that pass its admission and
nonzero checks.
The [cache proof](lean-goose/CachedSignature.lean) rules out a
noncanonical result after successful combination. Given the group
and combination results, it relates the signature read by `FinalSig`
to both the verification predicate and the checked round.
The [session trace](lean-goose/SessionWire.lean) relates successful
nonce generation, signing and combination results. Given these
results for the same signer and roster, the [draft](lean/SessionExact.lean)
reproduces the local nonce pair, share and final signature.
The [public call proofs](lean-goose/SessionCalls.lean) preserve
the nonce inputs and local share across peer submissions. Given a
successful setup and a full nonce roster, a successful last submission
establishes the trace for the bytes returned by `FinalSig`.
The [session proof](lean-goose/Collection.lean) carries the bound
message and signer order from `Sign` through each `CombineSig` call.
The [public collection proof](lean-goose/CombineSig.lean) tracks
each peer slot and shows that a rejected last share leaves the
round full without changing the cached signature.
The [retry proof](lean-goose/AbortedRound.lean) covers a session
copy that registers the missing nonce after a failed `Sign`. The
roster can fill, but neither handle can sign or collect a share.
The [signing proof](lean-goose/Consume.lean)
shows that `Sign` clears the shared callback even when the roster is
incomplete. With a full roster and the callback resources from
`Start`, [the public signing proof](lean-goose/SignFromStart.lean)
relates the stored share to that callback's response. The
[session constructor proof](lean-goose/NewSession.lean) follows the
32-byte read, optional message copy and nonce generation. It places
the local pair at the signer index and leaves every share empty.
The [signer checks](lean-goose/Start.lean) cover invalid inputs
through the roster lookup. For a matching signer, the
[nonce proof](lean-goose/NonceGen.lean) follows both hash calls and
checks the returned points in each message mode, conditional on
expansion, array equality and slice conversion.
The [atomic exchange proofs](lean-goose/NonceGuard.lean)
show how the first caller can claim a permission. Under exclusive
ownership, the callback proof follows the exact function returned by
`Start` through message binding, share computation and the self-check.
A repeat call fails even after an unsuccessful first call. Connecting
the concurrent invariant to that function remains open.
