# Ideal-oracle proofs for libp521

> The byte-level signing paths below describe draft 6. See the [Waystone proof
> status](../docs/wiki/specs/waystone.md#which-proofs-need-to-change)
> for the current Go implementation. The typed challenge is still 256 bits.
> [WaystoneVerifier.lean](WaystoneVerifier.lean) uses the new codecs for the
> final check in the additive-tweak game. The full byte games still use
> the earlier SHAKE256 transcripts.

For the Waystone profile, [`decision_iff_typed`](WaystoneVerifier.lean)
relates the [rule exported to Rocq](../lean-rocq/README.md) to the
typed verifier. It identifies the exact query the game would make.
The concrete verifier computes SHA256. The game gets its answer from
the shared oracle. `wire_advantage_eq` compares two games that use
that same oracle.

[Draft 6](../docs/wiki/specs/packed.md) uses 66 bytes for both a packed
point and a full-width scalar draw. A packed point includes the parity of its y
coordinate. We keep the low 521 bits of a scalar draw and interpret them
modulo the group order $n$. The [public challenge](ChallengePrefix.lean)
uses 32 bytes and fits directly into the scalar field.

The [VCVio walkthrough](../docs/wiki/verification/vcvio.md#packed-points)
shows how the parity bit changes the commitment bound. To compare the
experiments, see [draft 1](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a/lean-vcv)
for the original x-only games, [draft 2](https://github.com/Roasbeef/libp521/tree/1a7dd77c9eadc101af1a216560a207bde8a3181a/lean-vcv)
for 66-byte draws with x-only commitments, and [draft 3](https://github.com/Roasbeef/libp521/tree/0bc5e768eda96d2da4974345478c156b64f9ab45/lean-vcv)
for packed points with 98-byte draws.

The [Lean correctness proof](../lean/) explains why a signature from
an honest signer verifies. Now suppose you can ask that signer to
sign messages of your choice. After seeing the replies, how likely
are you to produce a valid signature on a new message?

[VCVio](https://github.com/Verified-zkEVM/VCVio/tree/a67dc14a18c8fb0327b8d23d7207652d5f318c29)
is a Lean library for writing cryptographic experiments and proving
claims about their probabilities. We use it to make the rules of each
experiment explicit. Which queries can the participant make? Which
replies get reused? What counts as winning?

## What are we proving?

| Protocol | What the participant gets to do | What the result tells us |
| --- | --- | --- |
| [Schnorr](CompactWire.lean) | Request signatures, query the hash and submit a signature on a fresh message. | A bound relates success in the byte-level game to the success of a discrete-log solver. |
| [Tweaked Schnorr](TweakedSchnorr.lean) | Choose a new public tweak and message after each reply. | The [typed single-user bound](../docs/wiki/verification/tweaked-schnorr.md) counts freshness by final key and message. It uses fresh random nonces and a 256-bit challenge. |
| [HD derivation](RelatedTree.lean) | Follow watch-only paths from related public keys and request private descendants below a hardened first step. | The distinguishing bound includes seed guesses, sampling bias and discrete-log recovery. [Normal-only exposures](NormalExposure.lean) rule out replacing the private scalar independently. |
| [MuSig2](MuSigAGMLazyTrial.lean) | Publish nonce pairs, choose keys and tweaks later, probe the same byte oracle as the signer and verifier. | [Declared wins](MuSigAGMLazyRecord.lean) reduce to a one-more log experiment plus a dependent-equation term and explicit sampling costs. Full unforgeability remains open. |
| [Adaptors](AdaptorAdaptive.lean) | Request signatures and pre-signatures before and after a challenge. | Completing a fresh challenge with its issued nonce reduces to discrete log. |

See the [security proof gaps](../docs/wiki/open-questions.md#security-proof-gaps) for the scope of each result.

The [original live game](MuSigRawLive.lean) uses an untweaked roster
fixed at nonce generation. The [reservation game](MuSigReservations.lean)
models a separate run in which the peer sees the nonce pair first.
Neither game mixes both kinds of session.

Each game specifies which calls to the extendable-output function (XOF) it
models as reads from an ideal source of random bytes. For example,
the [earlier MuSig2 game](MuSigRawLive.lean#L3) uses a fixed
function for the roster and nonce binding coefficient. In the
[online reservation game](MuSigAGMLazyTrial.lean) the signer,
verifier and peer read those bytes from the same lazy oracle.

The theorems leave two questions open. How well does SHAKE256 realize
the ideal model? Does the [Go implementation](../lean-goose/) follow
the specification on every input?

## How a game works

Take Schnorr. The experiment samples a key and gives the public key
to a program called the *adversary*. That program can make requests
to an *oracle*, an interface whose replies the experiment controls.
A signing request returns a signature or failure. A hash request
returns bytes. The adversary can use earlier replies to choose later
requests, up to the bounds in the theorem.

At the end, [the verifier](SchnorrWireExperiment.lean) checks the
submitted message and signature. A valid signature wins only if the
message never appeared in a signing request. Even a failed request
records the message. This is what *fresh* means in this experiment.

VCVio lets us write the requests once and change how the experiment
answers them. Comparing the resulting probabilities is the basis of a
*game hop*. Sometimes the probabilities are equal. Other times we have
to bound how much they can differ.

## Does packing the signature change the bound?

The signer hashes the same 66-byte nonce point in both games.
[The compact game](CompactWire.lean) gives the adversary 131-byte
signatures, including when it chooses a message based on earlier
replies. The [expanded game](SchnorrEnd.lean) uses 132 bytes internally.

To compare them, `adapt` forwards each request once. It compresses every
successful signing reply, passes failures through and leaves raw hash
queries alone. The theorem
`sign_roundtrip` checks that decoding a compact reply recovers the
original signing result. The adapter expands the submitted signature
before verification.
An invalid header or length maps to an empty string, which fails before
a challenge query. [The codec proofs](../lean/Compact.lean) show why
two accepted encodings cannot represent the same signature.

`game_eq` proves equality of the two computations, including the query
logs and the freshness check. `budget` preserves both query bounds.
Together they give `compact_euf_cma` the same probability bound as
`wire_euf_cma`. This argument covers single-signer Schnorr. The MuSig2
and adaptor games still use expanded signatures internally.

## Try two reads at the same address

Suppose the signer reads 66 bytes from the XOF. A public query then
asks for 32 bytes at the very same input. Should the experiment sample
another 32 bytes?

Here’s the program inside [`same_address_prefix`](SchnorrPrefixNonce.lean#L31).
The variable `a` is the exact byte string sent to the XOF.

```lean
    let prog : OracleComp (PrefixWorld tail) (Bytes × Bytes) := do
      let privateAnswer ← askPrefix true a 66
      let publicAnswer ← askPrefix false a width
      return (privateAnswer, publicAnswer)
    let out := (simulateQ rawBare prog).run st
```

* `OracleComp` describes which requests the program can make and the
  type of its answer. Here it returns two byte strings. The arrows
  bind each reply to a name.
* `simulateQ` supplies the handler. [`rawBare`](TwoRoleOracle.lean#L224)
  uses one table for both the private and public roles. The first
  request at an address samples a block. Further requests there read
  prefixes of that same block.
* `.run st` starts the computation with a given table. The result
  includes the two replies and the updated table.

VCVio writes the probability of an event as `Pr{let z ← out}[...]`.
Here `z.1` selects the pair of replies, leaving the updated table
aside. The last two lines of the statement are

```lean
    Pr{let z ← out}[
      z.1.1.extract 0 (min 66 width) = z.1.2.extract 0 (min 66 width)] = 1 := by
```

Call the replies $u$ and $v$. We can write that claim more compactly.

$$
\Pr[u[0:k]=v[0:k]]=1,\qquad k=\min(66,\mathrm{width}).
$$

The 32 bytes must match. At width 68, the first 66 must match.
The last two bytes were never in the signer's reply. This is a
statement about the distribution of all runs. We don't estimate that
probability by running the program many times.

One subtlety matters for our drafts. Asking for a longer prefix of
the same XOF output keeps the address fixed. Changing the requested
length **inside the [protocol framing](../lean/SecurityTranscript.lean)**
changes the input bytes and therefore the address.

In `libp521/v6` the mask and nonce requests specify 66 bytes, while
the challenge requests 32 bytes. Each request includes a framed label.
[`encodeCell_inj`](SchnorrRoute.lean#L128) separates `schnorr/aux` from
`schnorr/challenge`, and [`cell_disjoint`](SchnorrLogCoverage.lean#L31)
separates both from `schnorr/nonce`. A raw probe can still repeat any
one of those inputs byte for byte.

## Why does this matter for a forgery?

We'd like to answer signing requests in a proof without having the
signing secret. One step gives the signer's private nonce reads and
the public queries separate tables. The example above shows exactly
when a caller could notice the change. If the two roles ever read the
same address, the replies from separate tables could disagree.

The [overlap proof](SchnorrLogCoverage.lean) accounts for that event.
For a nonzero signing key, the logged probes and masks then suffice to
recover a candidate scalar that matches the packed public key.
The proof can count that outcome alongside a successful forgery.

Another step replaces the low 521 bits of a fresh draw, taken modulo $n$,
with a uniform scalar. Since $n$ does not divide $2^{521}$, some scalars have
one more preimage than others. For a small example, reduce a uniform
three-bit number modulo 3. The eight inputs give us

| Result | Inputs | Probability |
| --- | --- | --- |
| 0 | 0, 3, 6 | 3/8 |
| 1 | 1, 4, 7 | 3/8 |
| 2 | 2, 5 | 2/8 |

A test that asks “did I get 2?” succeeds with probability $1/4$
instead of $1/3$. The gap is $1/12$. For the P-521 draw, the
[one-draw proof](P521WideChallenge.lean#L79) computes the largest
such gap over all tests. Replaying a cached answer adds no new draw.

What would a successful forger give us? Given a point $P=dG$, the
*discrete-log problem* is to recover $d$. [The final reduction](CompactWire.lean)
uses the forger as a subroutine in a program that tries to recover
that scalar. The theorem gives a lower bound on the program's success
in terms of the forgery probability and the number of queries allowed.
It accounts for the changes of game along the way. The solver's runtime
and the hardness of discrete log remain separate questions.

## Check the example locally

From the repository root with [elan](https://github.com/leanprover/elan)
installed, build the security workspace first. The first build fetches
the dependencies and can take some time.

```sh
(cd lean-vcv && lake build Security)
```

This workspace uses [Lean 4.36.0](lean-toolchain) and a
[pinned VCVio revision](lakefile.toml). It compiles the shared
[protocol definitions](../lean/) under that toolchain. The arithmetic
and Goose workspaces keep their own toolchain.

Now specialize the prefix theorem to an empty input and an empty
table. Setting `tail := 2` allows blocks of 68 bytes.

```sh
(cd lean-vcv && lake env lean --stdin <<'EOF'
import SchnorrPrefixNonce
open P521.Spec.SchnorrRoute

#check same_address_prefix (tail := 2) #[] 32 ∅
#check same_address_prefix (tail := 2) #[] 68 ∅
#print axioms same_address_prefix
EOF
)
```

Look for `min 66 32` and `min 66 68` in the two statements printed
by `#check`. Both end in `= 1`. The last command lists the axioms
used by the proof. [Security.lean](Security.lean) checks that the
results it lists depend only on `propext`, `Classical.choice` and
`Quot.sound`. Each theorem still has its own hypotheses.

## Guide to the proofs

Start with [the packed commitment bound](../docs/wiki/verification/vcvio.md#packed-points).
The longer walkthroughs on that page describe the original x-only games.
The detailed results below cover [Schnorr](#schnorr-with-a-packed-commitment),
[MuSig2](#musig2-sessions-and-aggregate-forgery),
[HD paths](#hardened-children-and-descendant-paths) and the
[byte-level reduction](#from-the-byte-level-schnorr-game-to-discrete-log).

[FreshDraw](FreshDraw.lean) and [MasterExposure](MasterExposure.lean)
use the [exact zero count](HardenedWide.lean) for a uniform 66-byte
prefix. A zero signing nonce or master secret triggers rejection.
An HD child tweak can be zero. The MuSig2 product law requires
cache misses at both nonce addresses.

## Schnorr with a packed commitment

The [codec](P521Schnorr.lean) maps a finite commitment to its x
coordinate and y parity. The typed game has a separate identity symbol.
The [Schnorr proof](ShortChallenge.lean) uses this left inverse to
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
  `e max(0, e/(qH+1) - 2^-256)`. This is a reduction, not a hardness proof.

[ShortChallenge.lean](ShortChallenge.lean) instantiates the reduction with
the verified P-521 group, its generator and full public keys.
It translates recovery of the original scalar to ordinary
discrete-log recovery. [SchnorrCurve](../lean/SchnorrCurve.lean) relates
the byte verifier to the group equation, shows that an accepted signature
parses into valid points and a canonical scalar, and equates the checked
signature from a wide draw to the packed signer’s response (or rejection on
zero). Identity is a reserved typed value, not a wire key or nonce.
The typed game samples keys and nonces over the full field, including
zero. Challenges are uniform in `Fin (2^256)`. [SchnorrEnd](SchnorrEnd.lean) accounts
for the difference between these draws and the wire game.

For $M = 2^{521}$ and $r = M \bmod n$, the [total variation
distance](P521WideChallenge.lean#L79) from a uniform scalar is
$r(n-r)/(nM)$. [`draw_comparison`](P521WideChallenge.lean#L56) places
the gap between $2^{-263}$ and $2^{-262}$ for each fresh 66-byte draw.
For the 98-byte draw in draft 3, the gap lies between $2^{-266}$ and
$2^{-265}$. Repeated reads of the same address reuse the first draw.

## Exact profile and local game changes

* [SecurityTranscript](../lean/SecurityTranscript.lean): `query_inj`
  separates labels, requested output lengths and lists of inputs for a
  fixed profile ID when lengths fit unsigned 64-bit fields. This is
  about the inputs to `expand`, not collision freedom of its outputs.
* [WideScalar](../lean/WideScalar.lean): the 66-byte encoding and the
  integers below `M = 256^66` are in bijection. `wide_hits` counts all
  128 possible high prefixes for each low 521-bit value, then counts
  the preimages of each residue modulo `n`. `wide_bias` bounds the probability gap
  from uniform by `(M % n)/M < 2^-262` per fresh uniform draw. It does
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
* [HDOracle](../lean/HDOracle.lean) proves the 66/64-byte split by a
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
no signing oracle.

[AdaptorAdaptive](AdaptorAdaptive.lean) adds adaptive signing and
pre-signing queries. `completion_bound` isolates the remaining term,
a fresh accepted completion for which the executable extractor fails.
[`extract_fails_iff`](AdaptorAdaptive.lean) identifies exactly the
different-nonce case for two accepted inputs.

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

### MuSig2 sessions and aggregate forgery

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
  that return 66 bytes on every request for that width. From an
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
* [MuSigWide](MuSigWide.lean) proves `Live.wide_live_bound`. The [32-byte
  challenge](../docs/wiki/verification/musig-short.md) has exactly the
  managed oracle's distribution. `Live.averaged_bound` averages over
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
  a public simulation of the live game and unrestricted individual
  extraction remain open.
* [MuSigAGMPoints](MuSigAGMPoints.lean) expands the packed signature
  equation over the generator, Alice's key and published pairs.
  [MuSigAGMTrace](MuSigAGMTrace.lean) preserves the reservation log.
  [MuSigAGMGame](MuSigAGMGame.lean) answers requests from public points
  and solves for $2q+1$ logs using at most $2q$ queries whenever a
  signature gives an independent equation. [MuSigAGMDraw](MuSigAGMDraw.lean)
  charges the distance for $2q$ independent reduced nonce draws.
* [MuSigAGMProbeTrial](MuSigAGMProbeTrial.lean) runs a bounded peer
  through the reservation API. [MuSigAGMOracleGame](MuSigAGMOracleGame.lean)
  bounds overlaps between adaptive probes and private nonce reads.
  [MuSigAGMShared](MuSigAGMShared.lean) applies the rank argument to
  two selected points in the shared cache's query order.
* [MuSigAGMTransfer](MuSigAGMTransfer.lean) compares the live trial
  and the scheduled game given a joint distribution.
  [MuSigAGMStream](MuSigAGMStream.lean) constructs one stream with
  the scheduled replies at every width. Its distribution still has
  to match the live experiment for `live_of_law` to apply. The
  [walkthrough](../docs/wiki/verification/musig2-security.md#how-much-does-the-comparison-cost)
  explains the terms in that comparison.
* [MuSigAGMLazyTrial](MuSigAGMLazyTrial.lean) starts with an empty
  byte table. [MuSigAGMLazyCouple](MuSigAGMLazyCouple.lean) fills
  private addresses first. [MuSigAGMLazyDeclare](MuSigAGMLazyDeclare.lean)
  preserves first-use declarations when the reference probes miss
  those addresses.
* [MuSigAGMLazyRecord](MuSigAGMLazyRecord.lean) retains the peer
  transcript, submission, verdict and declaration check. See the
  [online bound](../docs/wiki/verification/musig2-security.md#what-does-the-online-bound-leave-open)
  and [MuSigAGMLazyStage](MuSigAGMLazyStage.lean) for the remaining
  rank term and the hypothesis on the distribution of each schedule.
* [MuSigDeTweak](MuSigDeTweak.lean) removes the public offset from each
  branch. [MuSigIndividual](MuSigIndividual.lean) isolates one signer
  for a designated roster, including the fixed second coefficient.
  [MuSigPublicFork](MuSigPublicFork.lean) turns this into a discrete-log
  reduction when there are no signing requests.
* [MuSigChecked](MuSigChecked.lean) answers adaptive claim-and-sign
  requests for a given table of pairs. [MuSigTwoRuns](MuSigTwoRuns.lean)
  keeps one algebraic log budget across resets and charges incompatible
  equations. [MuSigReservationBridge](MuSigReservationBridge.lean)
  checks publication, binding and signing on a supplied tape.
  [MuSigPools](MuSigPools.lean) accounts for four histories using two
  pools. [MuSigBindingCollision](MuSigBindingCollision.lean) bounds
  collisions across distinct addresses. [MuSigMarginal](MuSigMarginal.lean)
  groups wins by the final roster and separates the cost of changing its
  weights. [Walk through the games](../docs/wiki/verification/musig2-security.md)
  to see what still separates this simulation from the live fork.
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

## Hardened children and descendant paths

* [HardenedAdaptiveSecurity](HardenedAdaptiveSecurity.lean) lets an
  adversary see the parent xpub, query the raw XOF before choosing one
  hardened index, obtain the full private child (or rejection), and query
  again. In the balanced-prefix experiment the advantage is at most
  discrete-log recovery from the simulated transcript.
  [HardenedExtraction](../lean/HardenedExtraction.lean) bounds the
  separate full-prefix distribution gap by less than 2^-262 and proves
  exact parent-key recovery if a *normal* child's scalar is exposed with
  the parent xpub. [HardenedWide](HardenedWide.lean) combines the two
  bounds for a fresh 66-byte prefix and an independent 64-byte chain
  code. `hardened_130` charges the simulator's recovery probability plus
  `(256^66 % n) / 256^66`, strictly below `2^-262` for the statistical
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
* [MasterExposure](MasterExposure.lean) takes a fresh 66-byte master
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

## From the byte-level Schnorr game to discrete log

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
public table with a uniform 32-byte challenge cache plus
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
memoized game plus `(qH + 2*qS + 1) * drawEpsilon`. This conservatively counts a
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
