# Ideal-oracle proofs for libp521

These experiments use [draft 3](../docs/wiki/specs/packed.md) and its
98-byte draws. The [x-only games](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a/lean-vcv) live at the draft 1 revision.

Start with the [VCVio walkthrough](../docs/wiki/verification/vcvio.md)
for worked examples of the three protocol experiments.

Run `cd lean-vcv && lake build Security`. This workspace pins Lean 4.36.0
and [VCVio](https://github.com/Verified-zkEVM/VCVio/tree/a67dc14a18c8fb0327b8d23d7207652d5f318c29).
It builds the shared source in [lean](../lean) under that toolchain,
without changing the separate arithmetic and Go proof workspaces. A cold
build needs Mathlib and other dependencies; `lake exe cache get` can
pre-fetch the Mathlib cache. [Security.lean](Security.lean) rejects
dependencies on axioms other than `propext`, `Classical.choice` and
`Quot.sound` for the listed results.

These proofs **do not establish concrete SHAKE256 security or end-to-end
security of all Go protocols**. They prove reductions for the stated
random-oracle experiments and give byte-level bridges from the profile.
The remaining cross-game assumptions are listed below.

[FreshDraw](FreshDraw.lean) and [MasterExposure](MasterExposure.lean)
use the [exact zero count](HardenedWide.lean) for a uniform 98-byte
prefix. A zero signing nonce or master secret triggers rejection.
An HD child tweak can be zero. The MuSig2 product law requires
cache misses at both nonce addresses.

## Schnorr with a packed commitment

The [codec](P521Schnorr.lean) maps a finite commitment to its x
coordinate and y parity. The typed game has a separate identity symbol.
The [Schnorr proof](NormalizedSchnorr.lean) uses this left inverse to
recover the original point from its encoding.

* `complete` verifies the original response. `sound` extracts from
  two accepting transcripts with a common commitment and distinct challenges.
* `hvzk` maps the ordinary simulator's commitment through the same codec.
  The challenge and response stay unchanged.
* `predictability` bounds the probability of guessing the encoded commitment
  by `1/N` for a uniform draw from a field of size `N`. Encoding preserves
  the distinction between a point and its negative.
* `euf_cma` applies VCVio's Fiat–Shamir reduction. Given a finite scalar
  field of size `N`, a group on which scalar multiplication by the
  generator is bijective, and at most `qS` sign and `qH` hash queries,
  set `e = max(0, Adv - qS (qS + qH) / N)`. The reduction solves the
  discrete-log relation with probability at least
  `e max(0, e/(qH+1) - 1/N)`. This is a reduction, not a hardness proof.

[P521Schnorr.lean](P521Schnorr.lean) instantiates the reduction with
the verified P-521 group, its generator and full public keys.
It translates recovery of the original scalar to ordinary
discrete-log recovery. [SchnorrCurve](../lean/SchnorrCurve.lean) relates
the byte verifier to the group equation, shows that an accepted signature
parses into valid points and a canonical scalar, and equates the checked
signature from a wide draw to the packed signer’s response (or rejection on
zero). Identity is a reserved typed value, not a wire key or nonce.
The typed security theorem still samples keys, nonces and challenges over
the full field, including zero. [SchnorrEnd](SchnorrEnd.lean) accounts
for the difference between these draws and the wire game.

[P521WideChallenge.lean](P521WideChallenge.lean) gives the exact
one-draw total variation distance: for M = 256^98 and r = M mod n it is
r(n-r)/(nM). This is for a fresh 98-byte answer, not an independent
replacement of repeated answers.

## Exact profile and local game changes

* [SecurityTranscript](../lean/SecurityTranscript.lean): `query_inj`
  separates labels, requested output lengths and lists of inputs for a
  fixed profile ID when lengths fit unsigned 64-bit fields. This is
  about the inputs to `expand`, not collision freedom of its outputs.
* [WideScalar](../lean/WideScalar.lean): the 98-byte encoding and the
  integers below `M = 256^98` are in bijection. `wide_hits` counts the
  full periods plus the remainder for any Boolean event after reduction
  modulo the actual order `n`. `wide_bias` bounds the probability gap
  from uniform by `(M % n)/M < 2^-264` per fresh uniform draw. It does
  not treat a repeated query as independent.
* [SchnorrOracle](SchnorrOracle.lean): for a valid signing input, with a
  fixed mask/challenge profile and a nonce-only table, `run_fresh`
  replaces a miss at the actual masked-secret address by a uniform wide
  sample; `run_hit` and `run_replay` preserve a prior answer, even on
  rejection. [The signer lemma](../lean/SchnorrNonceROM.lean) uses
  `signChecked`, including the self-check. The full wire reduction below
  handles an overlapping probe by recovering a witness.
* [MuSigOracle](MuSigOracle.lean) proves a two-draw hop for the actual
  `start` in either message mode when neither address was seen. It also
  proves replay and preservation for a different fresh input.
  [MuSigPrior](../lean/MuSigPrior.lean) bounds the number of 32-byte
  seeds hitting either address in a prior list of length `q` by `q`,
  for fixed other fields. This is not multi-party unforgeability or
  a proof of nonce-state management.
* [HDOracle](../lean/HDOracle.lean) proves the 98/64-byte split by a
  bijection even after conditioning on a tweak event. It separates
  public normal derivation from the hardened hidden-input condition.
  [HDSecurity](HDSecurity.lean) bounds the coupled master experiment's
  distinguishing gap by `q/N` for `N` distinct equal-width valid seeds,
  a uniform choice independent of the common setup, and at most `q`
  baseline probes. Reading this as a random-oracle game requires an
  ideal table and independent replacement with the same stream law.
  It is not an adaptive HD-tree or related-key exposure proof.

## A pre-signature and signature with a common nonce

[AdaptorPair](AdaptorPair.lean) lets a player choose a key, message,
nonce and two responses after receiving a random adaptor point.
`extract_wire` proves that when both Lean verifiers accept, the
executable extractor returns the scalar difference. `success_le_dlog`
bounds the chance of producing that pair by a discrete-log experiment.
[Try the game](../docs/wiki/verification/adaptor-security.md) to see
why the same packed nonce matters. This experiment gives the player
no signing oracle. Adaptive adaptor unforgeability remains open.

## Adaptive nonce and derivation games

* [SchnorrReplay](SchnorrReplay.lean) compares a single lazy nonce oracle
  with separate signing and probe caches over adaptive queries. The event
  probability changes by at most the probability that the same address
  is used by both sides, in either order. The private cache can be indexed
  by the public mask, public key, and message for a fixed signing key;
  identical masks still replay even if the auxiliary inputs differ.
  [SchnorrHidden](SchnorrHidden.lean) shows that a logged overlapping probe
  yields a discrete-log witness for the packed P-521 public key using
  only the public auxiliary inputs and raw probes. The local probability
  statement takes log coverage as a premise. The complete byte game
  proves it in [SchnorrLogCoverage](SchnorrLogCoverage.lean).
* [MuSigInteractive](MuSigInteractive.lean) extends the nonce hop to
  adaptive begin, finish, and nonce probes, with byte-level nonce generation
  on a shared lazy cache. Its independent-on-miss replacement preserves
  actual replay, including mixed hits. Finish consumes the handle even
  when the message or local nonce pair does not match; used handles cannot
  revive. [MuSigAdaptiveBound](MuSigAdaptiveBound.lean) charges a prior
  framed-address hit by at most sum_{i<s}(q0+2i)/2^256 for s monitored steps
  and an initial list of q0 addresses covering the cache. Begin
  fields must fit 64-bit lengths at every history. The experiment
  samples an independent seed after each adaptive choice. `adaptive_transcript` uses this budget for any
  event on the replies. The comparison game draws two independent
  blocks at each valid Begin and writes them to the cache. Later
  probes read those writes. This gives no bound on post-signing
  address discovery, scalar collisions or malicious-co-signer
  unforgeability.
* [MuSigFixed](MuSigFixed.lean) shows that caching nonce reads
  preserves round preparation and signing attempts. [MuSigReplay](MuSigReplay.lean)
  starts with a clean cache, which has no binding or challenge entries.
  Each supported run replays with its own final table, including
  invalid requests and repeated queries. With an empty initial state,
  `fresh_replay_bound` bounds the probability of a public history that
  no such profile and seed tape can reproduce after resampling.
  [MuSigReplayTrace](MuSigReplayTrace.lean) connects the same interpreter
  to a successful session trace and to rejected starts. For a successful
  start on a constructed roster, `rejected_finish_iff` characterizes a
  rejected draft attempt and the resulting spent slot. These trace
  implications hold separately for each expansion profile.
* [MuSigSupport](MuSigSupport.lean) proves the converse for profiles
  that return 98 bytes on every request for that width. From an
  empty state, a public history is possible exactly when it has a
  consistent replay.
  [MuSigReach](MuSigReach.lean) uses the SHAKE256 length theorem to
  realize a traced local pair and share in the cached game. The two
  commands must match the trace. The proof assumes that all existing
  cache entries agree with SHAKE256. The same condition permits a
  failed start or a rejection after a successful start on a
  constructed roster.
  These are support results and give no distributional equivalence.
* [MuSigHistory](MuSigHistory.lean) reconstructs the public handle
  list for a fixed strategy. Every successful share in either nonce
  game has a matching start, with no intervening finish on that
  handle. [MuSigIssued](MuSigIssued.lean) recovers the key and both
  points from the issued slot. `Authorized.equation` gets a checked
  row without requiring a completed aggregate signature.
  `session_authorized` uses a successful session trace to add the
  local start and finish when the strategy chooses those commands
  consecutively. The public checks use the supplied roster. To infer
  its construction from ordered keys, `Pending.roster` requires the caller to use
  `roster` for its start commands.
* [MuSigShare](MuSigShare.lean) derives the share equation from
  `checkShare`. Two rows with a common binding and distinct effective
  coefficients, or three independent rows, suffice for extraction
  when the signer key and public nonce pair match. `success_le_dlog`
  bounds the three-row event for a public-key-only adversary. It
  takes the roster and round as inputs.
* [MuSigForgery](MuSigForgery.lean) defines the interactive aggregate
  forgery event after the opponent chooses other keys and receives
  honest nonce pairs and partial shares. A release is recorded at
  Finish, so preprocessing does not bind the message early. The
  theorem `aggregate_le_ordered` relates the two freshness scopes,
  `Target.Wins.equation` parses a winning signature into the Schnorr
  group equation, and `Forgery.nonce_gap` charges at most
  `s*(s-1)/2^256` for changing nonce cache hits. A malicious-cosigner
  unforgeability reduction remains open.
* [MuSigScope](MuSigScope.lean) proves the exact difference between
  ordered and aggregate freshness. `Forgery.cached_ordered_le` charges
  the nonce sampling gap once, then splits the fresh game into
  aggregate wins and ordered wins with a release on another roster
  for the same aggregate key and message.
* [MuSigFork](MuSigFork.lean) uses VCVio's managed challenge oracle.
  `AggregateFork.candidate_bound` replays a program with at most
  `q` challenge queries. The wrapper makes a final verification query
  if the program returns a candidate. Both accepted traces name
  valid rosters containing the designated key.
  They agree on the aggregate key, nonce and message, which lets us
  extract the aggregate scalar. `Candidate.wins_iff` relates the
  equation to the wire check with the challenge computed by the
  fixed profile.
* [MuSigLive](MuSigLive.lean) gives the player, signer and verifier
  one challenge table. `Live.live_bound` ties both accepted traces
  to their command histories and cache states. [MuSigProfile](MuSigProfile.lean)
  recovers the earlier reply-only game under the fixed profile and
  identifies the verifier Boolean under the managed oracle.
* [MuSigWide](MuSigWide.lean) proves `Live.wide_live_bound`. The live
  game returns reduced scalar challenges. For at most L reads, the
  cost of switching to uniform scalars before replay is bounded by
  L times the one-draw distance. `Live.averaged_bound` averages over
  keys and player choices with a common query budget. The signer
  still uses its secret.
* [MuSigRaw](MuSigRaw.lean) routes a framed challenge using both
  packed points. [MuSigRawFork](MuSigRawFork.lean) couples the
  byte table to the managed scalar table, including the final read.
  [MuSigRawLive](MuSigRawLive.lean) proves `raw_live_bound` for
  a bounded peer with private memory and `raw_averaged_bound` over
  setup choices.
  `raw_trial` recovers the reply-only experiment for a fixed stream.
  Choose `.shared` to put both nonce slots, probes and challenges in
  the same byte table. `nonce_cost` proves that a probe consumes no
  challenge slot. `shared_trial` follows a stateful peer through the
  draft's signing and verification steps with a fixed stream. The
  roster and binding coefficient still use the fixed profile. A shared XOF across those domains,
  public-key-only signing simulation and individual extraction remain open.
* [MuSigTranscript](MuSigTranscript.lean) reconstructs the roster and
  round for a share from the ordered public bytes. `Transcript.read_iff` characterizes
  successful reads, including the final signature comparison and
  the slot bound. [MuSigSession](MuSigSession.lean) uses the shared
  [session trace](../lean/SessionModel.lean) to prove that every
  in-range signer yields an accepted row. `TranscriptFork.recorded_wins`
  connects three such traces with the same key and pair and a nonzero
  determinant to `TranscriptFork.success_le_dlog`. The adversary gets
  the public point and no signing oracle. These results don't show how
  to produce the three transcripts or prove MuSig2 unforgeability.
* [HardenedAdaptiveSecurity](HardenedAdaptiveSecurity.lean) lets an
  adversary see the parent xpub, query the raw XOF before choosing one
  hardened index, obtain the full private child (or rejection), and query
  again. In the balanced-prefix experiment the advantage is at most
  discrete-log recovery from the simulated transcript.
  [HardenedExtraction](../lean/HardenedExtraction.lean) bounds the
  separate full-prefix distribution gap by less than 2^-264 and proves
  exact parent-key recovery if a *normal* child's scalar is exposed with
  the parent xpub. [HardenedWide](HardenedWide.lean) combines the two
  bounds for a fresh 98-byte prefix and an independent 64-byte chain
  code. `hardened_162` charges the simulator's recovery probability plus
  `(256^98 % n) / 256^98`, strictly below `2^-264` for the statistical
  term. A previously queried address retains its answer. The caller
  supplies the rest of the table and stream tail. [HardenedMulti](HardenedMulti.lean)
  extends this to a budget of `k` distinct hardened siblings under
  one parent. It charges `k * prefixLoss` plus one recovery probability
  across the full transcript. For a uniform nonzero parent and fixed
  chain code, [`hardened_dlog`](HardenedDLog.lean) bounds this last
  probability by the success of a VCVio P-521 discrete-log solver.
  Decoding the packed parent fixes the sign of the scalar. The
  solver returns zero on the identity, so including zero in the
  discrete-log experiment costs no extra factor. The result covers
  one parent.
* [MasterExposure](MasterExposure.lean) takes a fresh 98-byte master
  prefix independent of a fixed 64-byte chain code. `master_wire_gap`
  covers randomized tests of the serialized constructor result under
  a trace for each prefix, allowing the profile to vary. Goose fixes
  the profile to `shake`. `master_hardened` starts from the reduced draw
  and charges one
  additional `drawEpsilon + 1/n` for the whole sibling experiment.
  Rejection returns false. The model excludes seed search and
  correlated probes at the master address.
* [SiblingWire](SiblingWire.lean) starts the exposure game with the
  serialized constructor result. `child_trace` establishes the shared
  private derivation relation and `child_reply` identifies the decoded
  result of every such trace. `wire_hardened` preserves the bound for
  this game. `master_runs` provides the required traces with a separate
  programmed profile for each fresh prefix. The sibling setup gets
  its own table.
* [MasterShared](MasterShared.lean) programs the original master
  expansion into the sibling table before any probe. Under an
  independent uniform secret seed of `w` bytes and a reference log
  bound of `q`, [MasterGuess](MasterGuess.lean) charges at most
  `q / 256^w` for this change. `opening_trace` identifies the parent
  on the programmed table. `shared_hardened` includes this loss in
  the discrete-log reduction.
* [Descendant](Descendant.lean) compiles a private suffix into raw
  reads. `play_descend` preserves the result and the complete log.
  [TreeExposure](TreeExposure.lean) lets the caller pick successive
  paths based on earlier replies. `shared_tree` charges one sibling
  draw per distinct hardened first index and counts explicit probes
  in the seed-guessing bound. Later steps use either derivation label,
  so they can't read the master address. The solver still sees them.
  Try the [two paths](../docs/wiki/verification/vcvio.md#which-reads-count-as-seed-guesses)
  that start at the same child.

[SchnorrRoute](SchnorrRoute.lean) routes the real public auxiliary and
key-bound challenge addresses to typed cells in a bounded random XOF.
All answers at one address are prefixes of one sampled block, including
raw probes at lengths different from the protocol call. A typed identity
challenge uses a separate reserved label. [SchnorrPrefixNonce](SchnorrPrefixNonce.lean)
gives an exact translation of the typed/raw query frontend back to one
shared raw table and the shared-to-split nonce proof on whole blocks.
This split still charges cross-role address overlaps, irrespective of
requested length, and keeps repeats within each role.

[SchnorrPrefixUniform](SchnorrPrefixUniform.lean) bounds reweighting
selected fresh wide cells over an adaptive run, without changing the
tail law or reweighting replays as independent draws.
[SchnorrChallengeCoupling](SchnorrChallengeCoupling.lean) equates the
reweighted public table with a uniform scalar challenge cache plus
prefix completion, and proves an eager lookup after signing replays
the already sampled challenge.
[SchnorrTypedAdapter](SchnorrTypedAdapter.lean) gives a public-key-only
signing wrapper, including zero-to-failure, exact mask/message replay
and signature decoding. [SchnorrAdapterBudget](SchnorrAdapterBudget.lean)
proves the original wrapper's budget and the augmented eager budget
of `qS` signing calls and `qH + qS + 1` hash calls.
[SchnorrWireGame](SchnorrWireGame.lean) equates one frontend signature to
the checked byte signer for a fixed XOF table, and
[SchnorrWireLog](SchnorrWireLog.lean) records the actual mask and private
address without adding reads. [SchnorrDynamicLog](SchnorrDynamicLog.lean)
uses those masks as public data for the overlap scanner.

[SchnorrLogCoverage](SchnorrLogCoverage.lean) tracks the logs through
the final verifier. For a nonzero scalar, `byte_forgery_or_witness`
bounds the shared-table forgery probability by one event in the split
game. Either the forgery succeeds or the public logs yield a scalar
for `d • generator`. The verifier key `pk` is a separate input.
A run satisfying both counts once.

[SchnorrPhysical](SchnorrPhysical.lean) projects the reweighted raw
table onto the scalar challenge cache and the remaining bytes.
[SchnorrFrontendSplice](SchnorrFrontendSplice.lean) proves equality in
distribution for the joint result and logs, including verification.
For a matching nonzero signing key, [`byteGame_le_memo`](SchnorrWireBudget.lean)
bounds shared-table success by forgery or witness recovery in the
memoized game plus `(qH + 2*qS + 1) * drawEpsilon`. This counts a
nonce and a challenge per signing call, up to one selected cell per
probe and one possible final challenge.

[SchnorrMemoEager](SchnorrMemoEager.lean) compares the caches and
[SchnorrMemoLog](SchnorrMemoLog.lean) relates the signing logs. A
message absent from the wire history is absent from the typed signing
log, even when the adapter answered some requests from its cache.
[`memo_le_typed`](SchnorrMemoVerify.lean) sends either the original
forgery or the witness branch to the typed experiment.

[`wire_euf_cma`](SchnorrEnd.lean) combines these steps for a uniform
nonzero wire key and a bounded raw XOF. With wire success A, subtract
the wide reduction loss, truncate at zero and multiply by (n-1)/n
to account for the typed generator's additional zero scalar. Apply
the typed bound above with qS signing queries and qH + qS + 1 hash
queries. Both wire budgets must hold at every public key. The result
is a success probability bound for the constructed solver. It doesn't
bound its runtime or prove a concrete SHAKE256 instantiation secure.
