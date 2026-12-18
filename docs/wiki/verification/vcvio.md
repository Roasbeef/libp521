---
title: Reading the VCVio security proofs
type: walkthrough
updated: 2026-12-17
sources: [lean-vcv/Security.lean, lean-vcv/lake-manifest.json]
---

# Reading the VCVio security proofs

## Compact signing replies

The [codec](../../../lean/Compact.lean) relates the [131-byte signature](../specs/packed.md#final-signature-encoding)
to the expanded pair used inside the verifier. What if a caller chooses
the next message based on the first byte of its last signature?

[CompactWire.lean](../../../lean-vcv/CompactWire.lean) gives the caller
the compact bytes before it chooses its next request. Each signing
query goes to the existing signer once. A failed request still fails.
A raw probe passes through unchanged. At the end we expand the candidate
signature once, rejecting bad framing without asking for a challenge.

The `game_eq` theorem gives the same outcome and logs, and `budget`
preserves both query bounds. So `compact_euf_cma` gives the same
single-signer bound below. The separate MuSig2 replay theorem still
works with the expanded components.

## Packed points

Start with a nonzero signing nonce $k$. In draft 1 the verifier saw
only $x(kG)$. Both $k$ and $n-k$ produced that coordinate. In
[draft 6](../specs/packed.md), the high bit of $C(kG)$ gives the
parity of $y$. Pick a commitment and ask how many scalars could have
produced it. The left inverse in the
[codec](../../../lean-vcv/P521Schnorr.lean) gives the answer.

$$
\mathrm{lift}(C(kG))=kG,\qquad
\Pr_{k\gets\mathbb{Z}_n}[C(kG)=c]\leq\frac{1}{n}.
$$

This is a uniform scalar in the intermediate game. Zero maps to a
separate identity symbol. The wire signer rejects zero and uses
the low 521 bits of a 66-byte nonce draw. The [wire reduction](../../../lean-vcv/SchnorrEnd.lean)
accounts for both differences. With $h=q_H+q_S+1$, the commitment
prediction term falls from $2q_S(q_S+h)/n$ to $q_S(q_S+h)/n$.

What does masking change? The [counting proof](../../../lean-vcv/P521WideChallenge.lean)
shows that the low 521 bits are uniform. Each possible value comes
from 128 raw replies. Set $M=2^{521}$ and $r=M-n$. Among these
521-bit values the first $r$ residues have two preimages, the rest
one. The oracle still stores the full reply for later probes.
For $q_S$ signing requests and $q_H$ public probes,
the [wire game](../../../lean-vcv/SchnorrEnd.lean) charges at most

$$
(q_H+2q_S+1)\delta,\qquad
\delta=\frac{r(n-r)}{nM}<2^{-262}.
$$

This is a conservative budget. The proof charges each selected read
at the nonce rate. The actual challenge replacement has distance zero.

## The 256-bit challenge

[Does Schnorr need a full-width challenge?](schnorr-short.md)
walks through the two guesses in the proof and derives the replay bound.

Take a challenge address and ask the XOF for 66 bytes. The verifier
only needs the first 32. What happens if a caller later asks for byte 33
at that same address? The answer must agree with the earlier read.

[`splitCell`](../../../lean-vcv/ChallengePrefix.lean) writes the draw as
a 32-byte challenge and a 34-byte suffix. This is a bijection. Sampling
both independently and joining them gives exactly the original distribution.
The cache keeps the suffix and any further bytes requested by the game.

```lean
abbrev E := Fin (2^256)

def embed (x : E) : Scalar := x.val
```

Since $2^{256}<n$, distinct challenges remain distinct in the scalar field.
The [typed proof](../../../lean-vcv/ShortChallenge.lean) uses that fact
for special soundness. The commitment still comes from a full-width nonce.
The chance of repeating one fixed challenge is now $2^{-256}$.

With $h=q_H+q_S+1$, let $\epsilon$ be the adjusted wire advantage after
the draw and commitment losses in [`wire_euf_cma`](../../../lean-vcv/SchnorrEnd.lean).
The theorem bounds the reduction's success from below by

$$
\epsilon\max\left(0,\frac{\epsilon}{h+1}-2^{-256}\right).
$$

This bound does not establish 256 bits of concrete security. The
[MuSig2 replay](musig-short.md) also has to account for the other
signers' choices. An aggregate secret alone does not settle that game.

The [public encoding](../../../lean-vcv/SchnorrRoute.lean#L37) separates
the mask and challenge. The [disjointness proof](../../../lean-vcv/SchnorrLogCoverage.lean#L31)
shows that neither can have the private nonce address.

Try the actual statements after `cd lean-vcv && lake build Security`.
Save this in a Lean file and run `lake env lean` on that file from
the same directory.

```lean
import Security

#check P521.Short.predictability
#check P521.Spec.SchnorrCurve.Short256.p521_short_cma
#check P521.Spec.SchnorrRoute.uniform32_exact
#check P521.Spec.Security.draw_comparison
#print P521.Spec.SchnorrRoute.encodeCell
#check P521.Spec.SchnorrRoute.encodeCell_inj
#check P521.Spec.SchnorrAdapter.cell_disjoint
#check P521.Spec.SchnorrAdapter.wire_euf_cma
#check P521.Spec.SchnorrAdapter.CompactWire.compact_euf_cma
#check P521.Spec.HDOracle.Multi.shared_tree
#check P521.Spec.Security.AdaptorPair.success_le_dlog
#check P521.Spec.Security.MuSig.Live.RawChallenge.raw_averaged_bound
```

* **HD.** Follow [the simulation](../../../lean-vcv/HardenedDLog.lean)
  from the disclosed packed parent to `exact_log`. Recovering the
  encoded point fixes its sign. Normal derivation hashes that same
  packed key. Hardened derivation still hashes a scalar.
* **MuSig2.** In [a share](../../../lean-vcv/MuSigShare.lean), the
  coefficients of the nonce points are $1,b$. The coefficient of
  signer $i$'s key is $ea_i$. No parity corrections enter those
  coefficients. [The live game](../../../lean-vcv/MuSigRawLive.lean)
  still uses the secret during signing and a fixed profile for roster
  and binding hashes. Extracting an aggregate log leaves the malicious
  cosigner problem open.
* **Adaptors.** [Completion and extraction](../../../lean/AdaptorGroup.lean)
  give a discrete-log solver for [a pair of accepted responses](adaptor-security.md)
  with the same packed nonce. The [adaptive version](adaptor-security.md#what-if-the-player-can-request-signatures)
  also lets the player request signatures and pre-signatures.

## Where does SHAKE256 enter?

Pick a public input, say 32 zero bytes for `schnorr/aux`. Compute the
66-byte answer locally. Now ask the oracle for those same bytes. How
often do they agree?

```lean
import Security
open P521.Spec.Security.PrimitiveBoundary
#print address
#check shake_match
#check shake_distance
```

With SHAKE256 the answers always agree. With a fresh ideal cell the
chance is $256^{-66}$. [Lean proves](../../../lean-vcv/PrimitiveBoundary.lean)
the exact distance for this observation is $1-2^{-528}$. That rules
out just adding a small statistical error for replacing a public
function with an ideal oracle in *every* program. This experiment
never asks for a signature and says nothing about the probability of
forging one.

The [draft](../specs/packed.md) frames the profile, purpose, requested
length and each input. Changing the framed length changes the address.
A raw probe can still request a prefix of a longer answer at the *same*
address. Repeated reads must agree.

| Game | Which bytes does it use? |
|---|---|
| Schnorr | One table for 66-byte masks, nonces, challenges and bounded raw probes. Only the last two signing draws become scalars. |
| HD | The master and child split uses 130 bytes, with a 66-byte scalar input followed by a 64-byte chain code. The shared-table experiment programs the master address. The 32-byte wallet identifier is outside the exposure game. |
| [Online MuSig2 reservations](musig2-security.md#how-does-the-online-proof-work) | One lazy table answers peer probes and every nonce, roster, weight, binding and challenge query. |
| Adaptors | The adaptive solver runs both byte algorithms with the same fixed profile. It samples the signing key and receives the public adaptor point. |

In [Go](../../../internal/curve/expand.go), the callback is
`crypto/sha3.SumSHAKE256`. [`ExpansionSpec`](../../../lean-goose/Expand.lean)
assumes the returned slice owns the requested number of bytes and
agrees with the Lean expansion at that length. Neither that assumption
nor the game proves security of the concrete permutation. Switching to
HKDF-SHA512 would require a separately specified profile and vectors.

### What does the Schnorr solver spend?

Take $q_S=2$ signing requests and $q_H=3$ probes. How can one execution
make ten reads but charge only eight draws of bias?

```lean
import Security
open P521.Spec.SchnorrAdapter
#check byteGame_read_budget
#check byteGame_lift_budget
#check scan_bound
```

[Count each prefix read](../../../lean-vcv/SchnorrWireBudget.lean),
including cache hits. Add one for verification. Each signing request
can read a mask, a nonce and a challenge. The mask stays a byte string.

$$
N_{\mathrm{reads}}\le q_H+3q_S+1,\qquad
N_{\mathrm{charged}}\le q_H+2q_S+1.
$$

The [eager adapter](../../../lean-vcv/SchnorrCost.lean) also pairs
each logged mask with each raw probe. Here the scanner has at most six
candidates. `scan_bound` bounds the list length by $q_Sq_H$ per run.
It may stop at the first match. The bound counts neither repeated
runs of the solver nor local computation, byte lengths or cache lookup
costs. An adversary can do arbitrary local work between two queries.

## Which paths can a watcher follow?

Start at the [vector](../../../testdata/packed66/hd.txt) for `m/7'`.
Give a watcher its packed key and chain code. Ask for child 42, then
use *that reply* as the parent for child 17. Compare both fields of
the result with a private derivation followed by neutering.

```lean
import Security
open P521.Spec.HDOracle.Multi
#check watch_path
#print Tree.watch
#check play_watch
#check related_tree
#check normal_consistent
#check independent_normal
```

[`watch_path`](../../../lean-vcv/RelatedTree.lean) preserves the first
failing index too. Try replacing 17 with $2^{31}$. The public walk
rejects it before reading the table. For a normal edge the walk uses at
most one read. The read stays in the solver log. Its `hd/normal` label
rules it out as a guess at `hd/master`.

The experiment returns a distinguishing bit. For a uniform $w$-byte
seed, $32\le w\le64$, let $q$ budget potential master probes and $k$
limit the supply of distinct first hardened children. Write $M=2^{521}$
and $\rho=(M-n)/M$. In the [hardened step](../../../lean/HardenedExtraction.lean),
each of the 128 possible high prefixes has $M-n$ extra values.
The discarded fraction in the balanced simulation is therefore
$128(M-n)/2^{528}=\rho$. The real derivation never resamples. [`related_tree`](../../../lean-vcv/RelatedTree.lean)
bounds the difference in acceptance probabilities by

$$
\frac{q}{256^w}+\delta+\frac1n+k\rho+\Pr[\mathrm{DLog\ solver\ succeeds}].
$$

Private disclosures still start with a hardened child of one master.
Why keep this restriction? On a successful normal path anyone with the
parent xpub can check a proposed child's packed key and chain code.
[The real child always agrees](../../../lean-vcv/NormalExposure.lean).
Even with the correct chain code, an independent uniform nonzero scalar
agrees with probability at most $1/(n-1)$. This rules out that particular
simulation. It leaves open other simulations and private paths that
start normal and harden later.

## What if Alice publishes first?

In the [reservation experiment](../../../lean-vcv/MuSigReservations.lean),
Alice publishes a pair and a handle. Bob sees it before he selects
the roster, the ordered tweaks and Alice's position. He may interleave
handles and probe the byte oracle between moves.

```lean
import Security
open P521.Spec.Security.MuSig.Live.RawChallenge.Reservations
#print Move
#print bindPair
#print eligible
#check one_shot
#check Replay.aggregate_bound
```

**Try it.** Bind a pending handle to a valid group but give Alice the
wrong slot. The failed claim spends the handle. A malformed group fails
before the claim and leaves it pending. Signing from a ready handle
consumes it even on rejection. Only releasing a share spends freshness
for the final aggregate and message, across all rosters and tweak lists.
`one_shot` counts releases per handle. It does not rule out two equal
random seeds.

Let $c$ be the number of moves. Bound Bob's probes that route to
challenge cells by $q$ per move and $q_o$ when submitting his answer.
Allow one challenge per move and one final verification. For win
probability $p$ set

$$
Q=c(q+1)+q_o,\qquad \varepsilon=p.
$$

The challenge uses exactly 32 uniform bytes, so replay pays no
challenge reduction bias. The probability of extracting the aggregate scalar from two valid
histories is at least

$$
\varepsilon\max\left(0,\frac{\varepsilon}{Q+1}-2^{-256}\right).
$$

The histories agree on the final aggregate, message and nonce. They
can have different rosters or tweak lists. The output is a typed point
and scalar. The signer knows Alice's secret. To see how to remove
the other signers' contributions, follow [the individual extraction
proof](musig2-security.md). Try moving Alice to the second slot, where
her weight is always one. The walkthrough also shows which part of
the argument still needs Alice's secret.

## Can Bob sign without Alice?

Bob sees Alice's public key, chooses the other keys and interleaves
signing sessions. He can decide what to ask next after each reply.
In the [MuSig2 forgery game](../../../lean-vcv/MuSigForgery.lean), he
submits an ordered list of public keys, a message and a final signature.
Here is the entire win condition.

```lean
def Target.Wins (goal : Target) (scope : Scope) (sp : Profile) (pk : Bytes)
    (a : Strategy) (history : List Reply) : Prop :=
  pk ∈ goal.keys ∧ ∃ g, roster sp goal.keys = some g ∧
    verify sp g.pk goal.message goal.signature = true ∧
    ∀ t, Released a history t goal.message → ¬scope.same g t
```

The list must include Alice and aggregate successfully. The signature
must verify under that aggregate key. The last line asks whether Alice
already released a share for this message and signing group.

<details>
<summary>Alice sent her nonce pair. Bob aborted. Is the message still fresh?</summary>

Yes, provided she never released a share for the same group and message
in another session. If Bob waited for her partial signature before
aborting, that release counts even if Alice never saw a final signature.

</details>

What is the same group? The ordered rule compares the lists of keys.
The aggregate rule compares the resulting packed points.
[`ordered_split`](../../../lean-vcv/MuSigScope.lean) isolates exactly
the additional wins where Alice signed that message with a different
list that produced the same aggregate key.

The [live game](../../../lean-vcv/MuSigRawLive.lean) uses a known roster
at nonce generation and no tweaks. The [new reduction](musig2-security.md)
isolates one signer under additional restrictions.
The [reservation game](#what-if-alice-publishes-first) allows later
roster selection. One game covering both modes together as in the
[mixed example](../specs/vectors.md#draft-6) remains open.

## Replaying the x-only experiments

The detailed examples below describe draft 1. Use the
[matching sources](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a)
for their names, encodings and bounds. For draft 6 see the
[current experiment guide](../../../lean-vcv/README.md).

Suppose the Schnorr signer reads 98 bytes from the XOF at address
$a$. A caller then asks for the first 32 bytes at exactly $a$. What
should the caller get? Keep your answer in mind as we step through
the first Lean program.

This is a useful first example because all three P-521 drafts change
how we get bytes from a hash. Here's what we want to know in each case.

| Draft | What changed | What the proof measures |
| --- | --- | --- |
| [Schnorr](../specs/schnorr.md) | Wide draws, x-only points and a masked secret in the nonce input | Forging a signature on a new message, including the cost of changing the draw distribution |
| [HD derivation](../specs/hd.md) | A 98-byte tweak input followed by a 64-byte chain code | Distinguishing real and simulated children after a hardened first step |
| [MuSig2](../specs/musig2.md) | Two wide nonce draws, with or without a message at nonce creation | Handle consumption, prior nonce queries and what repeated shares imply |

The [Go inventory](coverage.md) asks whether the implementation computes
the specified result. Here we ask how well an adversary can do when
it chooses its next request after seeing earlier replies. We use
[VCVio](https://github.com/Verified-zkEVM/VCVio/tree/a67dc14a18c8fb0327b8d23d7207652d5f318c29)
to write those experiments as Lean programs and compare their probabilities.

Start with the [two reads](#run-a-two-query-experiment), then try
[signing](#follow-one-schnorr-signing-request),
[deriving a child](#follow-a-hardened-hd-exposure) or
[preparing a nonce](#follow-a-musig2-session). Pause at each question
before opening the answer. The Lean excerpts come from the linked
modules. If you already know VCVio, jump straight to a runnable proof.

| Try changing | Predict what happens |
| --- | --- |
| [The number of signing calls](#where-the-wide-reduction-costs-probability) | How much does a repeated message cost? |
| [The paths below a hardened child](#which-reads-count-as-seed-guesses) | Which reads can guess the seed? |
| [The handle bound](#can-a-retry-produce-a-share) | Can a failed signing attempt leave a usable nonce? |

To run the examples locally, start at the repository root.

```sh
cd lean-vcv
lake build Security
```

In the same directory, run the next block. `#check` prints a theorem's
type. Change `32` to `0` and predict which bytes the theorem compares.

```sh
lake env lean --stdin <<'EOF'
import Security
open P521.Spec.SchnorrRoute
#check same_address_prefix (tail := 2) #[] 32 ∅
#check same_address_prefix (tail := 2) #[] 100 ∅
EOF
```

## Run a two-query experiment

Open [`same_address_prefix`](../../../lean-vcv/SchnorrPrefixNonce.lean).
Call the private and public replies $u$ and $v$. With $w$ public
bytes requested, the claim is

$$
\Pr[u[0:k]=v[0:k]]=1,\qquad k=\min(98,w).
$$

Read the theorem from the inside out. Which line makes the two reads
share a table?

```lean
theorem same_address_prefix {tail : Nat} (a : Bytes) (width : Nat)
    (st : Cache Bytes (Raw tail)) :
    let prog : OracleComp (PrefixWorld tail) (Bytes × Bytes) := do
      let privateAnswer ← askPrefix true a 98
      let publicAnswer ← askPrefix false a width
      return (privateAnswer, publicAnswer)
    let out := (simulateQ rawBare prog).run st
    Pr{let z ← out}[
      z.1.1.extract 0 (min 98 width) = z.1.2.extract 0 (min 98 width)] = 1 := by
```

<details><summary>Show why 32 and 100 give different comparisons</summary>

1. `OracleComp (PrefixWorld tail) (Bytes × Bytes)` tells us which
   requests the program can make and what it returns. We haven't
   specified how to answer a request yet.
2. `simulateQ rawBare prog` chooses the handler. [`rawBare`](../../../lean-vcv/TwoRoleOracle.lean)
   ignores the role bit and uses a single table. The first miss samples
   a block of $98+\mathit{tail}$ bytes. A hit reuses the block.
3. `.run st` supplies the initial cache. The result pairs the program's
   answer with the final cache. In `z.1.2`, the first projection selects
   the program's answer and the second selects the public bytes.
4. `Pr{let z ← out}[...]` measures an event over the resulting
   distribution. The theorem says the common prefix agrees with
   probability one. Try `width = 32`, then `width = 100` with at least
   two tail bytes. The common prefix grows from 32 to 98 bytes.
   With a zero-width probe, both slices are empty.

The proof first reduces the comparison to two slices of one block
`x`. The two inequalities say that $k$ fits in each reply.

```lean
  have consistent (x : Raw tail) :
      (rawPrefix x 98).extract 0 (min 98 width) =
        (rawPrefix x width).extract 0 (min 98 width) := by
    rw [prefix_consistent x (min_le_left _ _), prefix_consistent x (min_le_right _ _)]
```

</details>

The wire adversary can request at most $98+\mathit{tail}$ bytes.
A raw prefix read at an existing address differs from changing a
length field **inside** the [framed address](../../../lean/SecurityTranscript.lean).
The latter can select a different table entry.

## Follow one Schnorr signing request

Read [`signLogged`](../../../lean-vcv/SchnorrWireLog.lean) alongside
[`signBody`](../../../lean-vcv/SchnorrWireGame.lean). Both read an
auxiliary mask, the private nonce block and a challenge. The logged
version retains the actual mask.

If the receipt is private, can keeping it change the signing reply?
Write $\pi$ for the projection onto the reply. We want
$\pi(\mathrm{logged})$ to have the same behavior as the original call.

```lean
theorem signLogged_erase (id : String) (tail : Nat) (d : Scalar) (ask : WireSign) :
    SignReceipt.answer <$> signLogged id tail d ask = signBody id tail d ask := by
  simp [signLogged,signBody,map_bind]
```

Here `<$>` applies `SignReceipt.answer` to the result of the program.
`map_bind` moves that projection through the oracle calls. The two
programs make the same requests in the same order.

The adversary sees the signing reply and can make raw XOF probes.
The [byte game](../../../lean-vcv/SchnorrWireExperiment.lean) checks
the submitted signature and asks whether the message is absent from
the signing history. A second signature on a previously requested
message doesn't win. Even a failed signing request records its message.

### Why split the table?

We'd like a simulator to answer signing requests without computing the
masked address from the secret key. First give the signer and public
probes separate tables for nonce addresses. The two games agree until
an address occurs in both roles. The example above is exactly where
they can diverge, even if the public read is short.

[`Covered`](../../../lean-vcv/SchnorrLogCoverage.lean) relates the
overlap flag to the intersection of the tables. It also records where
each private nonce address came from and which raw probes the caller
made. A malformed signature can fail without a final read. A parsed
one adds a public challenge read whose label is disjoint from the nonce
label. Either way, the invariant survives the last verification step.

On overlap, [`maskWitness`](../../../lean-vcv/SchnorrDynamicLog.lean)
uses the logged masks and probes to recover a candidate scalar and
checks it against the normalized public key. For nonzero $d$,
`byte_forgery_or_witness` gives

$$
\Pr_{\rm shared}[F] \leq \Pr_{\rm split}[F \lor W].
$$

$F$ means a successful fresh-message forgery. $W$ means the scanner
found a scalar for the even-$y$ representative of $dG$. We only
need overlap to imply $W$. A run satisfying both $F$ and $W$ counts once.

**Try it.** Suppose a run has both a forgery and an overlap. Which
branch of the proof needs the overlap?

<details><summary>Show why a single union event suffices</summary>

[The last three lines](../../../lean-vcv/SchnorrLogCoverage.lean)
start from a split run that has a forgery **or** an overlap.

```lean
  apply prEvent_mono_of_support
  intro z hz win
  exact win.imp_right (byte_overlap_witness id d hd pk tail a z hz)
```

`imp_right` leaves the forgery branch alone. On the right it turns
evidence of overlap into a witness. Both branches imply $F\lor W$
for this same run. Adding two probabilities would count the run twice.

</details>

### Where the wide reduction costs probability

Let $n$ be the group order, $M=256^{98}$ and $r=M\bmod n$.
Exactly $r$ residues have one extra preimage. The
[one-draw distance](../../../lean-vcv/P521WideChallenge.lean) is

$$
\delta=\frac{r(n-r)}{nM}.
$$

The [replacement](../../../lean-vcv/SchnorrUniform.lean) draws a uniform
scalar and then a uniform preimage of that scalar. Returning just the
scalar would lose the bytes a later probe can read. Repeated requests
reuse their answers, including a cached signing failure.

For a matching nonzero key, $q_S$ signing calls and $q_H$ probes,
[`byteGame_le_memo`](../../../lean-vcv/SchnorrWireBudget.lean) proves

$$
\Pr_{\rm shared}[F] \leq
\Pr_{\rm memo}[F \lor W] + (q_H + 2q_S + 1)\delta.
$$

Each signing call has two affected reads, the nonce and challenge.
The auxiliary mask keeps its original distribution. The final verifier
may read one more challenge. A cache hit needs no fresh draw,
but this upper bound still counts repeated calls.

**Try it.** With two signing calls and three probes, how many draws
does the bound charge if the second signing call repeats the first?

<details><summary>Show why the upper bound still charges eight draws</summary>

The [definition](../../../lean-vcv/SchnorrEnd.lean) counts calls.

```lean
def wideLoss (qS qH : Nat) := (↑(qH + 2*qS + 1) : ℝ≥0∞) * drawEpsilon
```

We have $3+2\cdot2+1=8$. The cache may save a draw. A uniform upper
bound must also cover requests that all miss. Run this example, then
change `8` to `7` to see the equality Lean can no longer close.

```sh
lake env lean --stdin <<'EOF'
import Security
open P521.Spec.Security P521.Spec.SchnorrAdapter
example : wideLoss 2 3 = 8 * drawEpsilon := by
  unfold wideLoss
  norm_num
EOF
```

</details>

### How often does a fresh draw reduce to zero?

Write $M=nQ+r$ with $0\le r<n$. For P-521, $r>0$. Which of
$0,n,2n,\ldots,Qn$ is too large to appear in a 98-byte draw?

<details><summary>Show why there is one extra multiple</summary>

None. Even $Qn=M-r$ is below $M$. Each complete block contributes
one multiple of $n$ and the partial block starts with one more.
[`wide_zero`](../../../lean-vcv/HardenedWide.lean) counts them exactly.

$$
\rho=\Pr[x\bmod n=0]=\frac{Q+1}{M}.
$$

The [Schnorr nonce](../../../lean-vcv/FreshDraw.lean) and the
[HD master scalar](../../../lean-vcv/MasterExposure.lean) each use
one such draw. For a valid MuSig2 session, both nonce draws must
be nonzero. Look for the two cache hypotheses in
[`fresh_success`](../../../lean-vcv/FreshDraw.lean).

```lean
theorem fresh_success {sp : Profile} {s : Session} {c : Cache}
    (hs : s.valid) (first : c (s.request sp.id .first) = none)
    (second : c (s.request sp.id .second) = none) :
    Pr{let z ← run sp s c}[z.1.isSome] = (1 - zeroRate)^2 := by
```

With both misses, distinct addresses give independent draws. The
probability of success is $(1-\rho)^2$. With a cached zero in one
slot, replaying the request fails with certainty. The product rule
doesn't apply to that replay.

</details>

### What the typed reduction establishes

The [typed experiment](../../../lean-vcv/P521Schnorr.lean) gives the
adversary a signing oracle and a scalar challenge oracle. EUF-CMA means
existential unforgeability under a chosen-message attack. The adversary
chooses the messages to sign and wins by signing a new one.

An x-only commitment can come from either $R$ or $-R$. The
[normalized protocol](../../../lean-vcv/NormalizedSchnorr.lean)
adjusts the nonce sign, proves honest verification and bounds the
probability of any one encoded commitment by $2/n$. With two accepting
responses to distinct challenges at the same lifted commitment,
subtracting the equations cancels that commitment.

For typed advantage $A$, $s$ signing queries and $h$ hash queries,
`p521_euf_cma` constructs a discrete-log solver with success at least

$$
e\max\left(0,\frac{e}{h+1}-\frac1n\right),
\qquad e=\max\left(0,A-\frac{2s(s+h)}n\right).
$$

That implication doesn't prove discrete logs are hard. It also doesn't
let us substitute the byte-game probability for $A$. The memoized
signer still uses $d$. The [augmented adversary](../../../lean-vcv/SchnorrOverlapForgery.lean)
uses a recovered scalar to sign a fresh message. Its
[typed budget](../../../lean-vcv/SchnorrAdapterBudget.lean) is
$s=q_S$, $h=q_H+q_S+1$. Here the extra calls complete the challenge
after signing and pay for one hash in `witnessForge`.
These count different operations from the wide-draw bound above.

### Putting the wire and typed games together

[`logged_covers`](../../../lean-vcv/SchnorrMemoLog.lean) proves the
direction of freshness we need. An adapter cache hit can answer a wire
signing request without calling the typed signer again. Every message
in the typed signing log still appears in the wire history. A fresh
wire message is therefore fresh for the typed verifier.

[`memo_le_typed`](../../../lean-vcv/SchnorrMemoVerify.lean) compares
the union event with the typed experiment at a fixed key. If the
scanner finds a witness, the adapter signs a message longer than any
message in the history. Otherwise it decodes the candidate, using `(none, 0)` if parsing
fails. Look for those two branches in
[`augmentedAdversary`](../../../lean-vcv/SchnorrOverlapForgery.lean).

```lean
      match maskWitness id p z.2.auxLog z.2.rawLog with
      | some witness => witnessForge witness (z.2.seen.map Subtype.val)
      | none => return (z.1.1.val,(unpack z.1.2).getD (none,0))
```

Now let $A_W$ be the byte game's success probability with a uniform
nonzero private key. The typed key generator samples all $n$ scalars.
Adding the term for zero can only increase the sum of success
probabilities. After dividing by $n$, we have the lower bound

$$
A \ge A_* = \frac{n-1}{n}
\max\left(0,A_W-(q_H+2q_S+1)\delta\right).
$$

[`wire_euf_cma`](../../../lean-vcv/SchnorrEnd.lean) uses $A_*$ in
place of $A$ in the typed reduction above. Its only explicit proof
hypotheses are the two query limits for every public key. The game
itself fixes the wire interface, key distribution and bounded XOF.
The conclusion bounds the success of a specific discrete-log solver.
It gives no running-time bound for that solver.

**Try it.** What happens when the wide-draw loss exceeds the wire
success probability?

<details><summary>Show why the lower bound becomes zero</summary>

[`adjusted`](../../../lean-vcv/SchnorrEnd.lean) works in the extended
nonnegative reals. Subtraction stops at zero, which implements the
maximum in the equation.

```lean
def adjusted (adv loss : ℝ≥0∞) : ℝ≥0∞ :=
  let k := ((n-1 : Nat) : ℝ≥0∞)
  (k * adv - k * loss) / n
```

Now read the full statement. `hS` and `hH` constrain the adversary.
`eps` subtracts the cost of simulating signatures. The expression
after `≤` is the probability that the solver succeeds.

```lean
theorem wire_euf_cma (id : String) (tail : Nat) (a : WireAdversary tail) (qS qH : Nat)
    (hS : ∀ pk, (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : ∀ pk, (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    let h := qH + qS + 1
    let eps := adjusted (wireAdvantage id tail a) (wideLoss qS qH) -
      ((qS : ℝ≥0∞) * (qS + (h : ℝ≥0∞)) * (2 * (n : ℝ≥0∞)⁻¹))
    eps * (eps / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv Scalar) ≤
      Pr{let x ← dlogExperiment generator (unnormalize (FiatShamir.cmaReduction
        rSigma keyGen Bytes (P521.NormalizedSchnorr.simulator Scalar generator codec)
        (augmentedAdversary id tail a) h))}[x = true] := by
```

When `adjusted` is zero, `eps` is zero too. The theorem still holds
but gives no positive lower bound on the solver's success.

</details>

## Follow a hardened HD exposure

Can we simulate the private child at `m/7'` given only the parent xpub?
In [P521-HD](../specs/hd.md), the hardened XOF input includes the
parent scalar $d$. Read the first 98 of the 162 output bytes as a
big-endian integer $x$. The child scalar is $z=(d+x)\bmod n$ and the
last 64 bytes are its chain code. If $z=0$, the caller gets a rejection.

In [`wideExperiment`](../../../lean-vcv/HardenedWide.lean), the adversary
gets the xpub and can probe XOF prefixes before choosing an index
and after receiving the child or rejection. What if it already read
one byte at the chosen hardened address? Check
[`WideWorld.play`](../../../lean-vcv/HardenedWide.lean#L72-L77).

```lean
  let table := if addr ∈ pre then w.table else program w.table addr answer
```

That read puts the address in `pre`. Only an unseen address
gets the fresh 162 bytes followed by the supplied stream tail.

### How can we sample the child without the parent scalar?

Write $M=256^{98}=nQ+r$ with $0\le r<n$. Set aside the last $r$ inputs.
Each of the $Q$ complete blocks of $n$ inputs yields every child scalar
once. So [`WideWorld.balance`](../../../lean-vcv/HardenedWide.lean#L87-L90)
draws the child scalar and block number independently.

```lean
  let z ← $ᵗ (Fin n)
  let q ← $ᵗ (Fin (256^98/n))
```

The simulator returns $z$ with an independent chain code, or rejects
on zero. Only the proof needs $d$ to match the pair $(z,q)$ to a
prefix in the real game. [`balancedPrefix`](../../../lean/HardenedExtraction.lean)
computes

$$
x=nq+((z-d)\bmod n).
$$

Assume the address is absent from `pre`, so the game uses the fresh
draw. Try $d=5$, $q=1$ and $z=0$. Which prefix matches the draw?
What would change if the simulator drew only nonzero scalars?

<details><summary>Show why</summary>

The prefix encodes $x=n+(n-5)=2n-5$. Adding the parent gives $2n$,
so the real derivation rejects. A simulator that retries on zero
would lose the rejection probability of $1/n$ in the complete blocks.

</details>

Now read [`wide_step`](../../../lean-vcv/HardenedWide.lean#L92-L99).
The test passed to `prefix_gap` runs the entire adversary.

```lean
  have h := prefix_gap (w.play d.val cc)
  rw [← balanced_uniform d.val d.property.2 (fun x => w.play d.val cc x.val = true)] at h
  simpa only [WideWorld.balance,bind_assoc,prEvent_norm,balanced_play] using h
```

The first line charges $r/M$ for the incomplete block. The rewrite
uses the [bijection](../../../lean-vcv/HardenedSecurity.lean) above to
replace a uniform draw from the complete blocks with $(z,q)$. The
last line identifies the resulting game with `adaptiveHard`.

### When can the output bits differ?

The [simulator](../../../lean/HardenedAdaptive.lean) leaves the table
alone and logs queries from both phases. If the balanced game and
simulator disagree, `adaptive_extract` proves that the log contains the
hardened address. Either it was already in `pre`, or a later probe
read the one address where the tables can differ. The address contains
the 66-byte encoding of $d$, so the simulator can check candidates
against the parent public key.

For the event $B$ that the adversary returns `true`,
[`hardened_162`](../../../lean-vcv/HardenedWide.lean#L159-L171) adds the
two bounds.

$$
\left|\Pr_{\rm real}[B]-\Pr_{\rm sim}[B]\right|
\leq \frac{r}{M}+\Pr_{\rm sim}[\text{recover a matching parent scalar}].
$$

`prefixLoss_lt` proves $r/M<2^{-264}$. The recovery probability
remains a separate term.
The game draws the fresh prefix and chain code independently. Setup
supplies the table, adversary and tail.

The [multiple-exposure game](../../../lean-vcv/HardenedMulti.lean)
allows raw probes between requests for up to $k$ distinct hardened
siblings. A repeated index reuses the cached answer, even a rejection.
A new index beyond the budget ends the game with `false`. The bound
charges $kr/M$ for all $k$ draws, including unused ones, plus one
recovery probability for the whole simulated log.

Setup supplies a tail per index. A random-XOF interpretation of either
game requires consistent sampling and enough tail bytes for every
probe. Neither game follows a path to a new parent.

### Does a matching candidate solve the discrete log?

Fix the chain code and sample the parent uniformly from the nonzero
scalars. Given $P=dG$, the [solver](../../../lean-vcv/HardenedDLog.lean)
can construct the parent xpub and run the simulator. It passes the
whole compressed point to the simulator.

```lean
def solver (cc : Bytes) (setup : PublicSetup) (k : Nat) : DLogAdversary Scalar Point :=
  fun _ p => if p = 0 then pure 0 else do
    let result ← simulate (pack (affinePoint p),cc) setup k
    return (result.2.getD 0 : Nat)
```

**Try it.** If the simulator reports $n-d$ instead of $d$, the two
points have the same x coordinate. Can the candidate pass the check?

<details><summary>Show why the parity bit matters</summary>

No. [`exact_log`](../../../lean-vcv/HardenedDLog.lean) unpacks both
compressed keys. Equality gives both affine coordinates, so a matching
candidate $a$ satisfies $aG=dG$. The generator has order $n$ and the
two scalars are canonical. Hence $a=d$. For nonzero $d$, the opposite
point has the other parity.

</details>

VCVio also tests the solver on the identity. The first branch returns
zero and always wins there. If the average success on nonzero inputs
is $p$, including zero gives $(1+(n-1)p)/n$, which is at least $p$.
So [`hardened_dlog`](../../../lean-vcv/HardenedDLog.lean) gives

$$
\left|\Pr_{\rm real}[B]-\Pr_{\rm sim}[B]\right|
\leq k\frac{r}{M}+\Pr[\text{the solver returns }d].
$$

The earlier recovery bound still applies to other parent distributions.
This specialization doesn't prove that a master key derived from a
particular seed source has the uniform distribution.

### What if the parent comes from NewMaster?

Fix the last 64 bytes of the expansion as the chain code. Assume the
first 98 bytes are fresh and uniform independently of that suffix.
For a seed of valid length, [`master_wire`](../../../lean-vcv/MasterExposure.lean)
starts from the [constructor trace](../../../lean-goose/MasterWire.lean)
and identifies the output for a given prefix. Goose fixes the profile
to `shake`. The probability theorem assumes a trace for every prefix
and allows the profile to vary with that prefix. With integer prefix
$x$ we pass $d=x\bmod n$ to

```lean
def root (d : Scalar) : Option Secret :=
  if h : d = 0 then none else some (parentSecret ⟨d,h⟩)

def serialize (cc : Block 64) (d : Secret) : HD.Wire := (be 66 d.val,cc.val)
```

**Try it.** Set $x=n$. What does a caller see, and why can't the
proof silently choose a different prefix?

<details><summary>Show how rejection enters the probability bound</summary>

The scalar is zero, so the caller sees `none`. A caller that tests
only for rejection can distinguish a retry from a single draw.
[`master_wire_gap`](../../../lean-vcv/MasterExposure.lean) bounds the
difference for any randomized test of the serialized result. Changing
a wide reduction to a uniform scalar costs at most $\delta$. Removing
zero from the uniform distribution costs at most $1/n$. The latter
term is the probability of zero under uniform scalar sampling, not
the [exact rejection rate](#how-often-does-a-fresh-draw-reduce-to-zero) of the wide draw.

</details>

Now run the hardened sibling experiment on success and return
`false` on rejection. The [composition](../../../lean-vcv/MasterExposure.lean)
uses the triangle inequality with a uniform nonzero parent as the
intermediate game.

$$
\left|\Pr_{\rm master}[B]-\Pr_{\rm sim}[B]\right|
\leq \delta+\frac{1}{n}+k\frac{r}{M}+\Pr[\text{the solver returns }d].
$$

```lean
  have gap := master_gap (exposeSiblings cc setup k)
  have same : (parents >>= fun d => exposeSiblings cc setup k (some d)) =
      experiment parents cc.val setup k := by
    simp only [exposeSiblings,experiment,pure_bind]
  rw [same] at gap
  exact (ENNReal.absDiff_triangle _ _ _).trans
    (add_le_add gap (hardened_dlog cc.val setup k))
```

The composition starts from the reduced scalar. A joint execution of
the Go constructor and child XOF remains outside this experiment.
It assumes a fresh master draw and excludes seed search and correlated
queries to the master address. It makes no claim about concrete SHAKE256.

### Follow the parent bytes into Derive

The [serialized experiment](../../../lean-vcv/SiblingWire.lean) starts
with the optional result of `NewMaster`. On rejection it returns
`false`. On success it gives the public setup the xpub, keeping the
66-byte private key and the chain code for each hardened request.
For a new index, look at the order of the fields in `childBytes`.

```lean
def childBytes (sp : Profile) (parent : HD.Wire) (i : Index) : Option HD.Wire :=
  let (t,c) := split sp "hd/hardened" [parent.2,parent.1,be 4 i.val]
  let b := be 66 ((num parent.1 + num (be 66 t)) % n)
  if b = Array.replicate 66 (0 : UInt8) then none else some (b,c)
```

**Try it.** Suppose the parent scalar is $d$ and the reduced tweak
is $n-d$. Does the caller learn the new chain code? What happens on
a second request for the same index?

<details><summary>Follow a rejected child through the cache</summary>

The 66-byte sum encodes zero. The reply is `none`, which carries no
chain code. The cache entry is `some none`, so the second request
returns the same rejection without consuming another draw. An
unvisited index has cache entry `none`.

</details>

[`child_trace`](../../../lean-vcv/SiblingWire.lean) constructs the
same relation that [`private_child_trace`](../../../lean-goose/HDWire.lean)
produces from the Go child result. `child_reply` proves that **any**
matching trace decodes to the draft's reply. That gives equality of
the two handlers, including the table carried into the next step.

[`wire_hardened`](../../../lean-vcv/SiblingWire.lean) transfers the
same bound to this experiment. Its constructor premise asks for a
trace at each prefix. `master_runs` supplies that family by programming
the master address separately for each prefix. The sibling experiment
still gets its table from the public setup. This construction does
not join those tables into a single oracle.

### Can a probe read the master draw?

Yes. [`coupledMaster`](../../../lean-vcv/MasterShared.lean) compares
two games with the same parent, setup, sibling draws and strategy.
The shared game puts the 162 master bytes at the framed seed address
before any probe. The reference game leaves that table entry alone.
Both reject a zero master. The first bit below is the shared result.

```lean
def coupledMaster (w : Nat) (cc : Block 64) (setup : PublicSetup) (k : Nat) :
    ProbComp (Bool × Bool) := do
  let o ← openings cc setup k
  let z ← $ᵗ SeedDraw w
  return (shared (be w z.val) cc o,(reference o).1)

def ProbeBudget (cc : Block 64) (setup : PublicSetup) (k q : Nat) : Prop :=
  ∀ o ∈ support (openings cc setup k), (reference o).2.length ≤ q
```

**Try it.** Make the first command a probe for one byte at a guessed
master address. Then ask for a hardened child. Can that child call
change the master entry? Would asking for all 162 bytes count as a
different seed guess?

<details><summary>Follow the two writes and the probe log</summary>

The labels `hd/master` and `hd/hardened` force different addresses.
Programming the child leaves the master entry alone. Asking for one
byte or 162 at the same address tests the same seed. Both requests
count against the log budget. Even a zero-length probe would count,
so the bound can overestimate the chance of a difference.

[`until_probe`](../../../lean-vcv/MasterShared.lean) uses induction on
the strategy. If the address is absent from the reference log, both
runs get the same replies and follow the same branches.

```lean
theorem until_probe (parent : HD.Wire) (tail : Index → Bytes)
    (seed : Bytes) (r : Stream) (a : Strategy) (s : Profile)
    (log : List Bytes) (cache : Cache) (xs : List Raw) :
    let fresh := wireFresh parent tail
    let normal := play fresh s log cache xs a
    masterAddr s seed ∉ normal.2 →
      masterAddr s seed ∉ log ∧
      play fresh (program s (masterAddr s seed) r) log cache xs a = normal := by
```

The log belongs to the reference run. We can fix that log before
sampling the seed. [`guess_bound`](../../../lean-vcv/MasterGuess.lean)
uses the last $w$ bytes of the framed address to show that one entry
matches at most one candidate of width $w$.

</details>

For a uniform independent secret seed of $32\le w\le64$ bytes and at
most $q$ raw probes on every supported reference run,
[`shared_hardened`](../../../lean-vcv/MasterShared.lean) proves

$$
\left|\Pr_{\rm shared}[B]-\Pr_{\rm sim}[B]\right|
\leq \frac{q}{256^w}+\delta+\frac1n+k\frac rM+
\Pr[\text{the solver returns }d].
$$

For $w=32$ and $q=2^{20}$ the first term is $2^{-236}$. It bounds
only the cost of sharing the master entry. The sibling budget $k$
still counts distinct hardened children of one parent. The experiment
fixes the chain code, samples the prefix independently, and assumes
the seed is independent of the public setup and its coins. The
caller supplies the rest of the table and stream tails. Interpreting
them as an ideal XOF requires consistent random streams. A length
check alone cannot establish seed entropy.

### Which reads count as seed guesses?

Ask for `m/7'/1/2'`, then `m/7'/1/3'`. Both requests start with
the same hardened child. Suppose every step succeeds. How many
distinct first children, descendant reads and explicit probes
does this take?

The [path strategy](../../../lean-vcv/TreeExposure.lean) has three
commands. In `derive`, the first index must be hardened. The remaining
path can mix normal and hardened indices. An empty path asks for
the first child itself.

```lean
inductive Tree where
  | done (bit : Bool)
  | ask (msg : Bytes) (len : Nat) (next : Bytes → Tree)
  | derive (i : Index) (path : List Nat) (next : Option Node → Tree)
```

<details><summary>Trace the two requests through the cache</summary>

| Request | First child | Reads below that child |
| --- | --- | --- |
| `m/7'/1/2'` | Draw and cache `m/7'` | `1`, then `2'` |
| `m/7'/1/3'` | Reuse `m/7'` | `1` again, then `3'` |

One sibling draw, four descendant reads, zero explicit probes.
The second read for `1` gets the same bytes. If the first child
was rejected, both requests would return `none` with no descendant
reads. A zero child further down the path stops that walk after
logging the read that produced it.

[`Tree.compile`](../../../lean-vcv/TreeExposure.lean) translates the
first step into a sibling request and the rest into raw queries.
The continuation sees only the final result.

```lean
  | .derive i path next => .reveal i fun parent =>
      descend id parent path fun out => compile id (next out)
```

</details>

Here is the distinction that matters for the bound. Let $L$ be the
full probe log and $G(L)$ the entries that could be master addresses.
If we log a path's reads to get $L'$, then

$$
G(L')=G(L),\qquad |L'|\leq |L|+|\mathrm{path}|.
$$

The [first equality](../../../lean-vcv/TreeExposure.lean) follows
from the labels. Neither `hd/normal` nor `hd/hardened` can equal
`hd/master`. The [length bound](../../../lean-vcv/Descendant.lean)
allows the walk to stop early.

```lean
theorem walkLog_guesses (s : Profile) (parent : Option Node) (path : List Nat)
    (log : List Bytes) :
    guesses s (walkLog s parent path log).2 = guesses s log := by
```

**Try it.** Check the explicit probe budget for the two requests
below. Then replace `.done true`
with `.ask #[] 1 fun _ => .done true`. Which number in the proof
has to change?

```sh
lake env lean --stdin <<'EOF'
import Security
open P521.Spec.HDOracle.Multi

def cousins : Tree :=
  let i : Index := ⟨2^31 + 7, by decide⟩
  .derive i [1, 2^31 + 2] fun _ =>
    .derive i [1, 2^31 + 3] fun _ => .done true

example : cousins.Fits 0 := by
  simp [cousins, Tree.Fits]
EOF
```

<details><summary>Check the budget and follow it into the theorem</summary>

Change `Fits 0` to `Fits 1`. The strategy charges every explicit
`ask`, even one with an empty address. The proof allows us to use
that conservative count for $q$. The first-child budget stays $k=1$.

[`play_descend`](../../../lean-vcv/Descendant.lean) proves that
running the compiled suffix gives the same reply and log as
walking the draft's private derivation steps. The cache and sibling
tape pass through unchanged. [`walkLog_trace`](../../../lean-vcv/TreeExposure.lean)
identifies the corresponding serialized output for a valid starting
node and in-range indices, given the private-step traces.

[`shared_tree`](../../../lean-vcv/TreeExposure.lean) now uses the
same bound as `shared_hardened`. In our original example the term
$q/256^w$ vanishes. The solver still sees all four descendant
reads. Filtering the log inside the game could let a later sibling
request overwrite an answer the strategy already saw.

The example checks the command budget. The theorem quantifies over
all strategies that meet it, including ones that choose the next
path from the previous reply. It protects one master with a hardened
first edge. It makes no claim that descendants of an exposed private
key remain secret.

</details>

### What changes for a normal child?

Now change `m/7'` to `m/7`. The xpub and index suffice to compute the
normal tweak $t$. For a successful derivation with child scalar $z$,
[`normal_recover_parent`](../../../lean/HardenedExtraction.lean#L252-L263)
proves that $(z-t)\bmod n=d$.

## Follow a MuSig2 session

A Lightning peer can send a nonce pair before it knows the message.
In that case the [nonce transcript](../../../lean/MuSigNonceROM.lean)
uses `musig/pre/nonce1` and `musig/pre/nonce2`. If the peer already
knows the message, it includes the message and uses `musig/nonce1`
and `musig/nonce2`. Both slots share a 32-byte seed. The labels give
them distinct addresses.

In the [interactive game](../../../lean-vcv/MuSigInteractive.lean),
the strategy chooses each command from the public replies so far.

| Command | Reply | Effect |
| --- | --- | --- |
| `begin` | A handle and public pair, or rejection | Success appends a live handle. |
| `probe` | 98 bytes at a framed nonce address | A repeat reads the cached answer. |
| `finish` | A partial signature or rejection | Consumes an existing handle, even if the message or local pair is wrong. |

**Try it.** Start with an empty cache. A successful `begin` binds
handle $h$ to message $m$. Call `finish` with $h$ and a different
message, then retry with $m$ and the right pairs. Which call returns
a share?

<details><summary>Show why</summary>

Neither. In [`step`](../../../lean-vcv/MuSigInteractive.lean), the
result of `attempt` selects the reply. Both replies consume $h$.

```lean
    let reply := match result with | some share => Reply.finished share | none => .rejected
    pure (reply, st.consume h)
```

After the first call, `st.handles[h]?` returns `some none`. The slot
exists, but its secrets are gone. The retry hits
`finish_rejected_spent`. Even if we insert more commands before the
retry, [`play_preserves_spent`](../../../lean-vcv/MuSigInteractive.lean)
proves the slot stays spent. The induction step takes the first
reachable reply and state, proves the handle is still spent, then
applies the induction hypothesis to the remaining commands.

```lean
    obtain ⟨⟨reply, st'⟩, reached, mem⟩ := mem_support_bind_peel _ _ reach
    exact ih _ _ (step_preserves_spent _ _ _ _ _ _ gone _ reached) mem
```

</details>

### Can a retry produce a share?

For an allocated handle $h$, write $S'=S.\mathrm{consume}(h)$.
We want to prove that for **any** message $m$ and pair list $P$,

$$
\Pr[\mathrm{finish}(S',h,m,P)\text{ rejects}]=1.
$$

Lean gives a stronger conclusion. The entire computation equals
`pure` of the rejection and the next state. Try to prove the example
using just [these two lemmas](../../../lean-vcv/MuSigInteractive.lean).

```lean
theorem consume_spent (st : State) (h : Nat) (bound : h < st.handles.length) :
    (st.consume h).spent h := List.getElem?_set_self bound

theorem finish_rejected_spent (nonce : NonceAlgorithm) (sp : Profile) (secret : Nat)
    (st : State) (h : Nat) (m : Bytes) (pairs : List Bytes) (gone : st.spent h) :
    step nonce sp secret (.finish h m pairs) st = pure (.rejected, st.consume h) := by
```

<details><summary>Compose the two lemmas and run the proof</summary>

```sh
lake env lean --stdin <<'EOF'
import Security
open P521 P521.Spec P521.Spec.Security.MuSig

example (nonce : NonceAlgorithm) (sp : Profile) (d : Nat)
    (st : State) (h : Nat) (m : Bytes) (pairs : List Bytes)
    (allocated : h < st.handles.length) :
    step nonce sp d (.finish h m pairs) (st.consume h) =
      pure (.rejected, (st.consume h).consume h) := by
  apply finish_rejected_spent
  exact consume_spent st h allocated
EOF
```

Read the tactics backwards. The goal after `apply` is
`(st.consume h).spent h`. The second line supplies exactly that
fact. Try removing the `allocated` hypothesis and the final argument
to `consume_spent`. Lean still needs a proof that the index is in
range. An immediate `finish` at an out-of-range index also rejects,
but there was no slot to clear. A later `begin` could allocate it.

</details>

### When can a fresh draw change a reply?

If the replacement samples only on cache misses,
[`play_eq_replacement`](../../../lean-vcv/MuSigInteractive.lean) proves
exact equality of the reply and state distributions, even with repeated
seeds. Now let every valid `begin` draw two new blocks and store both.
Later probes can still read those blocks. The games can diverge if
either address was already in the cache.

Let $E$ be any event on the public replies. Start with a list of $q_0$
addresses covering the cache. For $s$ commands,
[`adaptive_transcript`](../../../lean-vcv/MuSigAdaptiveBound.lean)
combines two inequalities using `.trans`.

$$
\left|\Pr_{\mathrm{cached}}[E]-\Pr_{\mathrm{fresh}}[E]\right|
\leq \Pr[\text{a begin hits the prior list}]
\leq \sum_{i=0}^{s-1}\frac{q_0+2i}{2^{256}}.
$$

```lean
  (transcript_gap sp secret strategy win steps history st seen log).trans
    (adaptive_hit_bound sp secret strategy fits steps history st seen)
```

Why count each earlier address only once for a pair? The strategy
fixes its request before the game draws an independent seed. If each
candidate field fits its 64-bit length prefix,
[`same_request`](../../../lean/MuSigNonceROM.lean) fixes both slot and
seed for a matching address. So each entry can match at most one
of the $2^{256}$ seeds across both slots, as
[`prior_hit_bound`](../../../lean-vcv/MuSigFreshBound.lean) proves.

Each command adds at most two addresses. For our three commands the
bound gives $(0+2+4)/2^{256}$, even though neither `finish` generates
a pair. Probes also count toward $s$. The bound covers prior-address
hits. It doesn't establish unforgeability against a malicious co-signer.

### Can one table explain the whole session?

Suppose the caller probes a nonce address, starts a session and
probes the same address again. The first answer can affect the
choice of the next command. Can we still replay all three replies
using the same secret and seed tape, but only the **final** table
for nonce reads?

For the cached game, yes. Let $C_i$ be the cache after command $i$.
Every later cache agrees with the entries already in $C_i$. For
$i\le j$ we have

$$
C_i(a)=\mathrm{some}(x)\quad\Longrightarrow\quad
C_j(a)=\mathrm{some}(x).
$$

On a hit the oracle keeps the old answer. On a miss it fills one
empty slot. [`read_once`](../../../lean-vcv/MuSigReplay.lean)
proves both cases. Applying it twice covers both NonceGen reads,
even if exactly one was a hit.

**Try it.** Suppose the final cache supplies the nonce reads.
Can a late probe change the binding coefficient or challenge
used in an earlier share?

<details><summary>Check which addresses a probe can write</summary>

No. The [cache invariant](../../../lean-vcv/MuSigFixed.lean)
reserves the two addresses used by `prepare` for each list of fields.

```lean
def Clean (sp : Profile) (c : Cache) : Prop :=
  ∀ l ∈ ["musig/binding", "schnorr/challenge"], ∀ xs, c (query sp.id 98 l xs) = none
```

An empty table satisfies `Clean`. The probe lets the caller choose
fields, but the game always frames them under a nonce label.
`Clean.store_nonce` uses the label in the header to preserve the
invariant. The cached profile therefore falls back to the original
profile for both reads in `prepare`. Even malformed pairs give
the same signing result.

```lean
theorem attempt_cached (sp : Profile) (c : Cache) (t : Option Secrets)
    (d : Nat) (m : Bytes) (pairs : List Bytes) (clean : Clean sp c) :
    attempt (cached sp c) t d m pairs = attempt sp t d m pairs := by
  simp only [attempt, share, prepare_cached sp c _ m pairs clean]
```

</details>

Now read [`play_replay`](../../../lean-vcv/MuSigReplay.lean).
The variable `z` pairs the public history with the final state.
The proof uses the final cache as a fixed expansion table and
starts with the original seed tape and handles.

```lean
theorem play_replay (sp : Profile) (d : Nat) (strategy : Strategy)
    (steps : Nat) (history : List Reply) (st : State) (clean : Clean sp st.cache)
    (z : List Reply × State) (reach : z ∈ support (play run sp d strategy steps history st)) :
    Clean sp z.2.cache ∧ (∀ q x, st.cache q = some x → z.2.cache q = some x) ∧
      replayPlay (cached sp z.2.cache) d strategy steps history
        {st with cache := z.2.cache} = z := by
```

**Try it.** Why prove that the first command works with *any*
later clean table that preserves its entries?

<details><summary>Read the induction step</summary>

```lean
    obtain ⟨⟨reply,next⟩,one,rest⟩ := mem_support_bind_peel _ _ reach
    obtain ⟨ok,ext,first⟩ := replay_one sp d _ st clean _ one
    obtain ⟨last,sub,replay⟩ := ih _ next ok rest
    refine ⟨last,ext.trans sub,?_⟩
    rw [replayPlay,first _ sub last]
    exact replay
```

The first line separates the first reachable reply from the rest
of the run. The induction hypothesis `ih` gives us `sub`, the proof
that the final table extends the intermediate one. The rewrite
`first _ sub last` replays the first command against that final
table. It returns the same reply, so the strategy sees the same
history when it selects the next command. `replay` handles the rest.

</details>

For the experiment that draws a seed after each command choice,
`transcript_replay` supplies a table and a seed list for every
supported public history. Now change the game to overwrite both
blocks at each valid `begin`. With an empty initial state, encodable
requests and $s$ commands, [`fresh_replay_bound`](../../../lean-vcv/MuSigReplay.lean)
gives

$$
\Pr_{\mathrm{fresh}}[\text{no consistent replay}]
\leq \sum_{i=0}^{s-1}\frac{2i}{2^{256}}.
$$

This is the prior-hit bound above applied to one event. A prior hit
can still yield a replay. The argument only needs the probability
of *no* replay in the cached game to be zero.

**Try it.** Check the numerator for three commands. Then change
the three occurrences of `3` that count commands to `4`. What
replaces `6`?

<details><summary>Run the bound for three commands</summary>

```sh
lake env lean --stdin <<'EOF'
import Security
open P521.Spec P521.Spec.Security.MuSig
open scoped ENNReal

example (sp : Profile) (d : Nat) (a : Strategy)
    (fits : ∀ h, Fits d (a h)) :
    Pr{let h ← transcript fresh sp d a 3 [] ⟨∅,[],[]⟩}[
      ¬Replays sp d a 3 h] ≤ (6 : ℝ≥0∞) / (256^32 : Nat) := by
  apply (fresh_replay_bound sp d a fits 3).trans
  norm_num [hitBudget, ← ENNReal.add_div]
EOF
```

The first three terms contribute $0+2+4=6$. The fourth adds $6$,
so use $12$ for four commands. Leave the 32-byte seed width alone.
For $q$ prior addresses, [`hitBudget_closed`](../../../lean-vcv/MuSigReplay.lean)
proves the numerator is $sq+s(s-1)$.

</details>

### Does every replay occur in the game?

Suppose we already have a table and a seed list that reproduce a
history $H$. Could the lazy oracle have sampled those answers?
For a profile that returns exactly 98 bytes for every input when
asked for 98,
[`support_iff_replays`](../../../lean-vcv/MuSigSupport.lean)
proves both directions from an empty state.

$$
H\in\mathrm{supp}(\mathrm{transcript}_{\mathrm{cached}})
\iff \mathrm{Replays}(H).
$$

```lean
theorem support_iff_replays (sp : Profile) (wide : FullWidth sp) (d : Nat)
    (a : Strategy) (steps : Nat) (h : List Reply) :
    h ∈ support (transcript run sp d a steps [] ⟨∅,[],[]⟩) ↔ Replays sp d a steps h := by
```

Read the forward direction as the replay proof above. For the reverse
direction, start with an empty cache. On each miss, choose the exact
98 bytes dictated by the replay. Every block can occur, including
one with leading zeros. On a hit, [`Agrees`](../../../lean-vcv/MuSigSupport.lean)
ensures the stored answer is already the one we need. This argument
also works when a probe and a signer read the same address.

**Try it.** Probe the same address twice. The public handle checks
accept any two probe answers. Can different answers occur in the
cached game?

<details><summary>Use the equivalence to prove the answers agree</summary>

```sh
lake env lean --stdin <<'EOF'
import Security
open P521 P521.Spec P521.Spec.Security.MuSig OracleComp

def probeTwice : Strategy := fun _ => .probe none .first []

example (d : Nat) (x y : Bytes)
    (ok : [.answer y, .answer x] ∈
      support (transcript run shake d probeTwice 2 [] ⟨∅,[],[]⟩)) :
    x = y := by
  rw [support_iff_replays shake shake_full] at ok
  obtain ⟨f,us,_,len,h⟩ := ok
  obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp len
  simp only [replayPublic,probeTwice,replayStep,List.cons.injEq,Reply.answer.injEq] at h
  exact h.2.1.symm.trans h.1
EOF
```

The rewrite replaces the probability experiment with a replay.
Both commands now read from the same fixed table. The final line
uses the two equalities with that table entry. The history is
newest first, so the first equality in `h` describes the second
answer.

</details>

With fresh resampling, [`fresh_outside`](../../../lean-vcv/MuSigSupport.lean)
bounds the probability of a history outside the cached game's
support by the same prior-hit budget. Membership alone gives no
useful lower bound on the probability of any one history.

### Where do the Go traces enter?

Take a local signer at roster position $i=1$ with no earlier
sessions. Its first handle is $h=0$. Which index identifies its
share in the list used to compute the final signature?

<details><summary>Compare the handle with the signer position</summary>

The handle selects the secret state to consume. Slot $i=1$
selects the public pair and share. [`session_replay`](../../../lean-vcv/MuSigReplayTrace.lean)
connects them using the [session trace](../../../lean-goose/SessionWire.lean).
The conclusion includes these equalities.

```lean
      replayPair sp (num sk) st u g i bound m pairs =
        (.began st.handles.length pair,.finished z,{st with handles := st.handles ++ [none]}) ∧
      pairs[i]? = some pair ∧ shares[i]? = some z ∧
      combine sp g m pairs shares = some sig ∧ verify sp g.pk m sig = true := by
```

If a matched signer's [start trace](../../../lean-goose/StartWire.lean)
rejects, `rejected_start` consumes the seed and allocates no handle.
After a successful start on a constructed roster, the draft's
`rejected_finish_iff` checks message binding, the local pair at $i$
and preparation of the round. A failure leaves the new slot spent.

</details>

The Go and VCVio proofs meet at deterministic draft operations.
The [public Go session proof](../../../lean-goose/SessionCalls.lean#L50-L57)
specializes the shared trace to SHAKE256. [`shake_size`](../../../lean/HDWidth.lean)
supplies the output length required by the support proof.

Now fix a successful trace. The strategy must ask for its start,
then immediately finish the new handle with the same message and
pair list as the trace. [`session_support`](../../../lean-vcv/MuSigReach.lean)
proves that the game can return the exact public pair and local
share together. With a fixed tape it uses the trace's actual
32-byte seed, consumes the handle and preserves earlier handles.
The game models the two local commands. The trace also contains
peer shares and a final signature, which the game doesn't generate.

The proof assumes that every existing cache entry agrees with
SHAKE256. An empty cache satisfies this condition. An unrelated
entry might never be read, so agreement everywhere is sufficient
and may be stronger than needed. With a supplied state the conclusion
covers the two new commands only. It doesn't establish that the
game generated the earlier history or that the two profiles have
the same distribution.

### Which session produced this share?

Open two sessions for the same signer. They receive handles 0 and 1.
Try to finish 0 with the wrong message, finish 1 successfully, then
retry 0 with the right message. Does finishing 1 change the answer
for 0?

The game stores nonce secrets. We can track the live handles without
seeing those secrets. The strategy reconstructs each command from
the earlier replies. For a successful start we record the roster,
signer slot, optional message and public pair.

```lean
structure Issued where
  group : Roster
  slot : Nat
  bound : Option Bytes
  pair : Bytes
```

<details><summary>Trace both handles, then check the retry in Lean</summary>

| Command | Reply | Public slots after the command |
| --- | --- | --- |
| Start the first session | Pair $A$ | $[A]$ |
| Start the second session | Pair $B$ | $[A,B]$ |
| Finish 0 with the wrong bound message | Rejected | $[\bot,B]$ |
| Finish 1 successfully | Share $z$ | $[\bot,\bot]$ |
| Retry 0 | Rejected | $[\bot,\bot]$ |

[`Authorized.retry`](../../../lean-vcv/MuSigHistory.lean) allows any
number of intervening replies. Histories put the newest reply first.
Try changing the handle on the last command to 2. Which premise
fails to establish that it's a retry?

```sh
lake env lean --stdin <<'EOF'
import Security
open P521 P521.Spec P521.Spec.Security.MuSig

example (sp : Profile) (pk m m' z : Bytes) (a : Strategy)
    (past : List Reply) (pairs pairs' : List Bytes) (reply : Reply)
    (liveIndex : 0 < (handles a past).length)
    (first : a past = .finish 0 m pairs)
    (last : a (.finished z :: .rejected :: past) = .finish 0 m' pairs')
    (ok : Authorized sp pk a (reply :: .finished z :: .rejected :: past)) :
    reply = .rejected := by
  exact Authorized.retry (between := [.finished z]) ok liveIndex first last
EOF
```

Both commands must name the same allocated handle. A request for
an unallocated index also rejects, but a later start can allocate
that index. This argument concerns handles. Distinct handles could
still hold identical public pairs if the signer repeated its seed
and inputs.

</details>

What about the successful share $z$? [`transcript_authorized`](../../../lean-vcv/MuSigHistory.lean)
covers every supported history in both nonce games from an empty
state. It doesn't charge a prior-hit probability. Even if a fresh
draw overwrites an old answer, the signer must use the pair stored
in the handle it actually issued.

```lean
def Issued.Checked (t : Issued) (sp : Profile) (pk m : Bytes) (pairs : List Bytes)
    (z : Bytes) : Prop :=
  t.group.keys[t.slot]? = some pk ∧
  (t.bound = none ∨ t.bound = some m) ∧
  pairs[t.slot]? = some t.pair ∧
  ∃ r, prepare sp t.group m pairs = some r ∧ checkShare t.group r t.slot z = some (num z)
```

[`Authorized.share`](../../../lean-vcv/MuSigHistory.lean) finds the
earlier start with no intervening finish of that handle.
[`Issued.accepts`](../../../lean-vcv/MuSigIssued.lean) decodes the
key and both points from that slot. `Authorized.equation` gives
the equation below **before any peer share is required**.

The game lets the caller supply a roster. Reconstructing its
weights and aggregate key requires the extra roster condition in
`Pending.roster`. For a successful [Go session trace](../../../lean-goose/SessionWire.lean),
`session_authorized` extends a history that already passes the public
checks. The strategy must choose the matching start, then finish the
newly allocated handle on its next command. The new slot ends up spent.

The public checks allow arbitrary probe answers and don't explain
rejections. Passing them alone doesn't show that the random oracle
game could produce the history. We still need a proof that turns an
aggregate forgery into multiple accepting shares.

### What if the same pair signs more than once?

Take a share that passes `checkShare` at a slot with signer point $P$
and public pair $(U,V)$. Let $b_i$ be the nonce binding coefficient.
To undo the aggregate nonce sign, multiply **both** the raw response
and the weighted challenge by that sign, giving $y_i$ and $c_i$.
The roster weight already includes the aggregate key sign.
[`ShareRow.equation`](../../../lean-vcv/MuSigShare.lean) gives

$$
y_i G=U+b_i V+c_i P.
$$

Subtract two accepted rows for the same $P,U,V$. In
[`ShareRow.subtract`](../../../lean-vcv/MuSigShare.lean), `rw` substitutes
both equations and `abel` cancels $U$.

```lean
  rw [sub_smul, equation hb, equation ha, sub_smul, sub_smul]
  abel
```

$$
(y_2-y_1)G=(b_2-b_1)V+(c_2-c_1)P.
$$

If $b_2=b_1$, the $V$ term vanishes too. We need $c_2\ne c_1$ to
divide by the remaining coefficient. With three rows, the proof
instead requires a nonzero determinant of the rows $(1,b_i,c_i)$.

[`ShareFork.success_le_dlog`](../../../lean-vcv/MuSigShare.lean)
turns an algorithm that produces such an accepting triple given only
the public key into a discrete-log solver. The theorem supplies no
signing oracle or method for obtaining those rows. It doesn't check
how the supplied rosters and rounds were constructed.

### Can we recover a row from a completed session?

Suppose Alice signs at slot 0 and we want to inspect Bob's share
at slot 1. We have the ordered keys, public pairs, shares, message and
final signature. We don't have Bob's seed. The
[reader](../../../lean-vcv/MuSigTranscript.lean) takes those public
inputs and a slot $i$.

```lean
def Transcript.read (t : Transcript) (sp : Profile) : Option ShareRow := do
  let g ← roster sp t.keys
  guard (combine sp g t.message t.pairs t.shares = some t.signature)
  let r ← prepare sp g t.message t.pairs
  let raw ← t.shares[t.slot]?
  return ⟨g, r, t.slot, raw⟩
```

**Try it.** Keep the shares and message fixed but replace the final
signature with different bytes. Could the reader still return Bob's
row if his individual share verifies?

<details><summary>Show why the final signature matters</summary>

No. Let $C$ be the result of running `roster` followed by `combine`,
let $\sigma$ be the supplied signature, and let $N$ count the shares. `Transcript.read_iff`
gives the exact condition for returning a row.

$$
\mathrm{read}\text{ succeeds} \iff C=\mathrm{some}(\sigma) \land i<N.
$$

The guard compares the recomputed signature with the supplied bytes.
Successful combination already implies that `prepare` succeeded, so
the second call to `prepare` cannot introduce a new failure.

</details>

What connects this reader to Go? The
[Goose proof](../../../lean-goose/SessionWire.lean) concludes with
`sessionTrace` under its session and callback hypotheses. The
[replay theorem](../../../lean-vcv/MuSigSession.lean) starts with that
same trace and an in-range slot. The two workspaces check these steps
separately.

```lean
theorem replay {t : Transcript} {sp : Profile} (ok : t.recorded sp) :
    ∃ row p u v, t.read sp = some row ∧
      t.points = (some (affinePoint p), some (affinePoint u), some (affinePoint v)) ∧
      row.accepts p u v := by
```

The proof uses `session_exact` to recover the roster and combination,
then `prepare_round` to identify the nonce pair at $i$. The share at
that same index passed `checkShare`, so we can apply `ShareRow.equation`
to Bob even though Alice was the local signer.

[`recorded_wins`](../../../lean-vcv/MuSigSession.lean) applies this
argument to three completed sessions. The selected slots can differ.
They must decode to the same $P,U,V$, and the determinant must be
nonzero. [`TranscriptFork.success_le_dlog`](../../../lean-vcv/MuSigTranscript.lean)
bounds the probability of producing winning transcripts given only
the public key. The solver reads public bytes. It never receives the
private session witnesses. Producing such transcripts from an
interaction with honest signers remains a separate proof obligation.

### What counts as a fresh MuSig2 forgery?

The [signing experiment](../../../lean-vcv/MuSigForgery.lean) gives an
opponent the honest signer's compressed public key. It can choose the
other keys, start sessions, publish nonce pairs before choosing a
message, ask the signer for partial signatures and probe the nonce
oracle. It finally returns only an ordered key list, a message and
one 132-byte signature. The experiment reconstructs the roster and
checks that signature with the shared Schnorr verifier. Every `Begin`
command must use a roster produced by the draft constructor.

A successful local share counts as a release for the message supplied
to `Finish`. That matters when `Begin` had no message. `Released.checked`
recovers the live handle and checked share from the public history.
`session_not_win` shows that a later signature on the same keys and
message fails the freshness test even if the signer never received
the other participants' shares.
Freshness excludes every released share on the same scope and message,
regardless of whether its bytes match the final signature.

The model keeps two freshness scopes. The ordered scope compares the
exact key list. The aggregate scope compares the x-only key that the
Schnorr verifier sees. The draft leaves the choice open.

### When do the freshness rules disagree?

Suppose Alice releases a share for message $m$ with roster $L$. Bob
returns an accepted signature for $m$ with a different roster $L'$
that also contains Alice. Both rosters produce the same x-only key.
Alice never released a share for $(L',m)$.

<details>
<summary>Which game counts Bob's signature as a win?</summary>

The ordered game counts it. The aggregate game excludes it because
Alice already signed for that key and message. If Alice had only
published a nonce pair, neither rule would count that as a release.

</details>

Write $O$ and $A$ for wins under ordered and aggregate freshness.
Let $C$ mean a release for a different roster with the same aggregate
key and target message. [The split](../../../lean-vcv/MuSigScope.lean)
is exact in either nonce game.

$$
\Pr[O] = \Pr[A] + \Pr[O \land C].
$$

```lean
theorem ordered_split (sp : Profile) (nonce : NonceAlgorithm)
    (game : nonce = run ∨ nonce = fresh) (adv : Opponent sp) (steps : Nat) :
    advantage sp nonce .ordered adv steps = advantage sp nonce .aggregate adv steps +
      Pr{let v ← observe sp nonce adv steps}[v.wins .ordered ∧ v.cross] := by
```

Why keep $O$ in the second term? Finding two rosters alone doesn't
produce a signature. And even if Alice released several shares for
other rosters, we count this execution once. Open the proof of
`Target.CrossRelease.checked` to see how it recovers the specific
`Finish` command, live handle and checked share.

`Forgery.cached_ordered_le` changes the nonce sampler **before** the
split. For $s$ commands from an empty cache, with uniform seeds and
fields that fit the framing, we pay $s(s-1)/2^{256}$ once. Bounding
the probability of $O \land C$ remains open.

### What does a replay fork recover?

A caller returns one final signature. How can we get a second equation
without asking for another signer's share? In the [typed challenge
game](../../../lean-vcv/MuSigFork.lean), VCVio records the first read of
each challenge address. For a candidate, the address contains the
message $m$ and the x-only encodings of the aggregate key $Q$ and
nonce $R$. The equations use their even lifts. The program may choose
the roster after earlier queries. Each candidate carries proof that
the draft constructed its key from a roster containing the designated
signer.

1. Run the program. An abort fails immediately. For a candidate,
   make the final verification read, reusing any cached scalar.
2. Locate the first read for the accepted signature. With at most
   $q$ challenge queries we have at most $q+1$ slots, including the final
   read. `selected_iff` proves every accepted trace selects a slot.
3. Replay the prefix to that read and draw a fresh scalar. Keep the
   fork if both runs verify at that slot with different challenges.
   VCVio proves the two traces agree on the address.

Subtract the two verification equations to cancel $R$.

$$
s_1G=R+e_1Q,\qquad s_2G=R+e_2Q,
\qquad (s_1-s_2)G=(e_1-e_2)Q.
$$

```lean
def extract (x y : Trace) : Scalar :=
  let e := (x.roCache x.target).getD 0
  let f := (y.roCache y.target).getD 0
  (e-f)⁻¹ * (x.forgery.2.2.s - y.forgery.2.2.s)
```

The cache lookups both succeed on a successful fork. If $\varepsilon$
is the probability that the wrapped program verifies, the probability
of obtaining both traces and a scalar $d_Q$ with $d_QG=Q$ is at least

$$
\varepsilon\max\left(0,\frac{\varepsilon}{q+1}-\frac{1}{n}\right).
$$

```lean
theorem candidate_bound (p : Program sp pk) (q : Nat) (budget : nmaHashQueryBound Bytes p q) :
    let ε := Pr{let x ← main (wrap p)}[x.verified = true]
    ε * (ε / (q + 1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let out ← replay (wrap p) q}[success out ∧
        ∃ x y, out = some (x,y) ∧ represents p x ∧ represents p y] := by
```

<details>
<summary>Follow the two paths through the Lean proof</summary>

The first step rewrites acceptance as selection using the budget.
Then `replay_bound` gives the two equations and the aggregate scalar.
To recover the rosters, follow each path back to the wrapper's output
with `valid_output`. An aborted attempt has no roster and fails its
verification check.

```lean
theorem candidate_bound (p : Program sp pk) (q : Nat) (budget : nmaHashQueryBound Bytes p q) :
    let ε := Pr{let x ← main (wrap p)}[x.verified = true]
    ε * (ε / (q + 1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let out ← replay (wrap p) q}[success out ∧
        ∃ x y, out = some (x,y) ∧ represents p x ∧ represents p y] := by
  intro ε
  have eq : ε = Pr{let x ← main (wrap p)}[(select q x).isSome] :=
    prEvent_congr_of_support _ _ _ fun _ mem => (selected_iff p q budget mem).symm
  rw [eq]
  refine (replay_bound (wrap p) q).trans (prEvent_mono_of_support _ _ _ ?_)
  intro out mem ok
  refine ⟨ok,?_⟩
  obtain ⟨x,y,_,_,rfl,_⟩ := ok
  obtain ⟨path,i,loc,second,_,hx,_,_,hy,rfl,rfl⟩ :=
    contextFork_success (main (wrap p)) (nmaForkBudget q) (.inr ()) (select q) mem
  have good (path : PFunctor.FreeM.Path (main (wrap p)))
      (sel : select q (PFunctor.FreeM.output _ path) = some i) :
      represents p (PFunctor.FreeM.output _ path) := by
    apply valid_output p _ _ (Fork.verified_of_forkPoint_eq_some Bytes sel)
    have reach := mem_support_replayFirstPath (main (wrap p)) path
    have image := Set.mem_image_of_mem (PFunctor.FreeM.output (main (wrap p))) reach
    rwa [← support_map,map_output_replayFirstPath] at image
  exact ⟨_,_,rfl,good path hx,good second.path hy⟩
```

</details>

<details>
<summary>Does this recover Alice's secret key?</summary>

It recovers the scalar for the aggregate key. The challenge address
doesn't contain the roster, so the second run could even name a
different roster with the same key. Isolating Alice's contribution
requires a further reduction that handles the other keys and weights.

</details>

### Can the signer and verifier read the same challenge?

Suppose Alice announces a nonce before she knows the message. Her
peer later chooses $m$ and queries the challenge at $(m,Q,R)$ before
asking for Alice's share. When Alice signs, which scalar should she use?

[`Live.finish`](../../../lean-vcv/MuSigLive.lean) checks the message,
local pair and key, then prepares the round. It reads the challenge
once and uses that answer for both the response and its local share
check. A failed Finish still consumes the handle. The peer, Alice and
the final verifier all read the same table.

```lean
def read (sp : Profile) (pk m rx : Bytes) : OracleComp World Scalar :=
  match SchnorrAdapter.decode pk, SchnorrAdapter.decode rx with
  | some key, some r => OracleSpec.query (spec := World) (.inr (m,some key,some r))
  | _, _ => pure (challenge sp pk m rx)
```

Here `pk` is the aggregate key. The last branch preserves the draft
calculation if a coordinate fails to decode. A final candidate has to
decode both coordinates, pass roster and freshness checks and carry
a canonical response. `parse_exact` recovers the precise output bytes.

<details>
<summary>What if the peer asks twice, or Alice rejects the share?</summary>

A second read of the same address returns the first answer. Even if
the local share check fails after a read, that answer stays in the
table. Rejection consumes the slot but releases no share. The proof
uses [`recorded`](../../../lean-vcv/MuSigLive.lean) to connect the
interaction, output and final read through the actual intermediate
cache states. Checking each stage in isolation would allow them to
disagree on repeated reads.

</details>

### Which experiment does the code run?

Choose the handler for the same program. First use
[`fixed`](../../../lean-vcv/MuSigProfile.lean), which evaluates the
draft challenge function. A reply-only plan already determines its
own earlier commands. `annotate` restores those commands and
`released_iff` shows the resulting log marks exactly the same releases.

```lean
theorem trial_fixed (nonce : NonceAlgorithm) (scope : Scope) (steps : Nat)
    (d : Forgery.Key) (plan : Plan sp) :
    simulateQ (fixed sp) (program nonce sp d scope (plain plan) steps >>= check) =
      Forgery.trial sp nonce scope steps (d,plan) := by
```

<details>
<summary>Follow the equality through the bindings</summary>

`interact_fixed` recovers the old transcript, including the original
seed draws. `check_fixed` handles parsing, both freshness rules and
the final Schnorr equation. This is equality for a given plan and key.

```lean
theorem trial_fixed (nonce : NonceAlgorithm) (scope : Scope) (steps : Nat)
    (d : Forgery.Key) (plan : Plan sp) :
    simulateQ (fixed sp) (program nonce sp d scope (plain plan) steps >>= check) =
      Forgery.trial sp nonce scope steps (d,plan) := by
  have start := interact_fixed nonce d.val.val plan steps [] ⟨∅,[],[]⟩
  rw [annotate] at start
  rw [program,simulateQ_bind,simulateQ_bind,start,bind_map_left,bind_assoc,
    Forgery.trial,map_eq_bind_pure_comp]
  apply bind_congr
  intro history
  simp only [plain,replies,simulateQ_pure,pure_bind,Function.comp_apply]
  exact check_fixed _ _ _ _ _
```

</details>

Now choose the managed oracle. The player can ask for challenges
while choosing commands and its final output. [`check_managed`](../../../lean-vcv/MuSigProfile.lean)
identifies the Boolean returned by `check` with the one the replay
fork uses. This is a second interpretation of the program. It gives
no bound on the difference between a fixed hash and a random oracle.

### How much do 98-byte challenges cost?

In [`wideGame`](../../../lean-vcv/MuSigWide.lean) each new address
receives a uniform 98-byte draw reduced modulo $n$. Here the player
can read the resulting scalar. It has no raw challenge-prefix API.

Allow $u$ commands, $q$ challenge reads per player action, and $v$
more at output. Each Finish adds at most one read. Reserve a final
slot for verification. The number of reads is at most

$$
L=u(q+1)+v+1.
$$

Fix the signing key, nonce sampler, freshness rule and bounded player.
Write $p$ for this wide game's win probability and $\delta$ for the
[one-draw distance](#where-the-wide-reduction-costs-probability).
A cache hit costs zero. Bounding misses by reads gives
$p\le\varepsilon+L\delta$ for the uniform game's win probability
$\varepsilon$. Put $e=\max(0,p-L\delta)$. The replay bound becomes

$$
\Pr[\text{two recorded traces and an aggregate scalar}]
\ge e\max\left(0,\frac{e}{L}-\frac{1}{n}\right).
$$

```lean
theorem wide_live_bound (nonce : NonceAlgorithm) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Player sp) (steps q qOut : Nat) (budget : a.bounded q qOut) :
    let p := program nonce sp d scope a steps
    let queries := steps*(q+1)+qOut
    let ε := Pr{let b ← wideGame p}[b = true] - ↑(queries+1) * drawEpsilon
    ε * (ε / (queries + 1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let result ← replay (wrap p) queries}[success result ∧
        ∃ x y, result = some (x,y) ∧ recorded nonce sp d scope a steps x ∧
          recorded nonce sp d scope a steps y] := by
  intro p queries ε
  have le : ε ≤ Pr{let x ← main (wrap p)}[x.verified = true] :=
    tsub_le_iff_right.mpr (wide_gap p queries (program_cost _ _ _ _ _ _ _ _ budget))
  exact (mul_le_mul' le (tsub_le_tsub_right (ENNReal.div_le_div_right le _) _)).trans
    (live_bound nonce sp d scope a steps q qOut budget)
```

<details>
<summary>Try four commands, two player queries per action and one at output. Do we pay twice for replay?</summary>

We allow $4(2+1)+1+1=14$ reads. We charge $14\delta$ once when
lower-bounding the first uniform run's success probability. Replay
then operates entirely in the uniform game.

</details>

### What if we draw the key and player first?

The challenger draws a nonzero key. The opponent sees its compressed
public key and can choose a player with its own private coins. Hold
this choice fixed across the two paths.

```lean
def setup (keys : ProbComp Forgery.Key) {q qOut : Nat}
    (choose : Bytes → ProbComp (Bounded sp q qOut)) :
    ProbComp (Forgery.Key × Bounded sp q qOut) := do
  let d ← keys
  let a ← choose (compressed d.val.val)
  return (d,a)
```

[`averaged_bound`](../../../lean-vcv/MuSigWide.lean) allows any key
distribution and a common budget $L$. Let $\bar p$ be the mean of the
wide-game probabilities, and $\bar e=\max(0,\bar p-L\delta)$.
We average the linear loss first. VCVio's Jensen inequality then
bounds the average replay success from below by

$$
\bar e\max\left(0,\frac{\bar e}{L}-\frac{1}{n}\right).
$$

The expectation on the right of the Lean theorem is over one draw
of the setup. Drawing a second key for the replay would change the
experiment.

<details>
<summary>Inspect the order of the average and the replay</summary>

```lean
theorem averaged_bound (nonce : NonceAlgorithm) (sp : Profile) (scope : Scope)
    (steps q qOut : Nat) (keys : ProbComp Forgery.Key)
    (choose : Bytes → ProbComp (Bounded sp q qOut)) :
    letI : MeasurableSpace (Forgery.Key × Bounded sp q qOut) := ⊤
    let queries := steps*(q+1)+qOut
    let p := fun x : Forgery.Key × Bounded sp q qOut => program nonce sp x.1 scope x.2.val steps
    let ε := (∫⁻ x, Pr{let b ← wideGame (p x)}[b = true] ∂𝒟[setup keys choose]) -
      ↑(queries+1) * drawEpsilon
    ε * (ε / (queries + 1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      ∫⁻ x, Pr{let result ← replay (wrap (p x)) queries}[success result ∧
        ∃ u v, result = some (u,v) ∧ recorded nonce sp x.1 scope x.2.val steps u ∧
          recorded nonce sp x.1 scope x.2.val steps v] ∂𝒟[setup keys choose] := by
  let : MeasurableSpace (Forgery.Key × Bounded sp q qOut) := ⊤
  intro queries p ε
  let acc := fun x => Pr{let t ← main (wrap (p x))}[t.verified = true]
  have le : ε ≤ ∫⁻ x, acc x ∂𝒟[setup keys choose] := by
    apply tsub_le_iff_right.mpr
    have gap := fun x => wide_gap (p x) queries
      (program_cost nonce sp x.1 scope x.2.val steps q qOut x.2.property)
    refine (lintegral_mono gap).trans ?_
    rw [lintegral_add_left Measurable.of_discrete,lintegral_const]
    exact add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
  refine (mul_le_mul' le (tsub_le_tsub_right (ENNReal.div_le_div_right le _) _)).trans ?_
  exact OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete (setup keys choose)
    acc _ _ _ (fun _ => prEvent_le_one _)
    (fun x => live_bound nonce sp x.1 scope x.2.val steps q qOut x.2.property)
```

</details>

For a local check, run `lake env lean` on a file in `lean-vcv`
containing the following lines.

```lean
import MuSigWide
open P521.Spec.Security.MuSig.Live
#print axioms trial_fixed
#print axioms check_managed
#print axioms wide_live_bound
#print axioms averaged_bound
```

### Can a peer read the challenge bytes?

Yes, in [the byte game](../../../lean-vcv/MuSigRawLive.lean). Suppose
Bob reads 32 bytes at a candidate challenge address. He later submits
his nonce pair to Alice. If her round uses that address, she computes
the challenge from the first 98 bytes. Bob asks for 110 bytes after
seeing Alice's share. What has to agree?

Bob can save the first answer in his private memory $\sigma$ and
consult it when he sees Alice's reply. His next action receives
that memory and the public command and reply history. Bob has no
direct access to Alice's seed tape or stored nonce scalars.

```lean
structure Peer (sp : Profile) (tail : Nat) (σ : Type) where
  initial : σ
  act : History → σ → OracleComp (Source tail) (Command × σ)
  output : History → σ → OracleComp (Source tail) Target
  built : ∀ log mem g i m next, (Command.begin g i m,next) ∈ support (act log mem) →
    roster sp g.keys = some g
```

Fix a bound of $98+t$ bytes with $t\ge12$. The table stores one
response $B$ per input. Write $B[:j]$ for its first $j$ bytes. Bob
gets $B[:32]$ and $B[:110]$, while Alice uses

$$
e=\mathrm{num}(B[:98])\bmod n.
$$

The input itself encodes the requested protocol width, 98. Asking
for another prefix keeps that input unchanged. Changing the width
inside the frame creates a different address.

```lean
def prefixAt (tail : Nat) (x : Bytes) (len : Fin (98+tail+1)) :
    OracleComp (Source tail) Bytes :=
  (fun v : Raw tail => rawPrefix v len.val) <$>
    (liftM ((Source tail).query (.inr x)) : OracleComp (Source tail) _)
```

<details>
<summary>What if Bob changes the aggregate key, or gives a malformed length?</summary>

The [router](../../../lean-vcv/MuSigRaw.lean) decodes both coordinates,
takes the remaining message and reconstructs the entire framed input.
Only an exact byte match counts. A new valid key makes a new address.
A malformed frame can still get a random answer, but it cannot select
a scalar query. The peer can choose which roster to use later.

```lean
def address (id : String) (h : Cell) : Bytes :=
  Security.query id 98 "schnorr/challenge" [h.2.2.val,h.2.1.val,h.1]

def route (id : String) (x : Bytes) : Option Cell :=
  (guess id x).filter fun h => address id h == x

theorem other_domain (id label : String) (width : Nat) (parts : List Bytes)
    (short : (text label).size < 2^64) (fits : width < 2^64)
    (away : label ≠ "schnorr/challenge" ∨ width ≠ 98) :
    route id (Security.query id width label parts) = none := by
  cases h : route id (Security.query id width label parts) with
  | none => rfl
  | some c =>
    have same := route_sound h
    unfold address at same
    have eq := domain_inj short (by decide) fits (by decide) same.symm
    exact (away.elim (fun ne => ne eq.1) (fun ne => ne eq.2)).elim
```

</details>

#### How do we replay a scalar while keeping the bytes?

Sampling a uniform scalar and serializing it as 66 bytes would
discard information Bob can observe. Instead, on a new challenge
address the adapter draws a scalar $e$, samples a uniform 98-byte
preimage of $e$ under reduction and appends $t$ independent bytes.
It caches the whole result. Here is the miss path.

```lean
def fill (id : String) (tail : Nat) (x : Bytes) : OracleComp World (Raw tail) :=
  match route id x with
  | none => liftComp ($ᵗ Raw tail : ProbComp _) World
  | some h => do
    let e ← OracleSpec.query (spec := World) (.inr (tag h))
    liftComp (SchnorrAdapter.liftWithTail tail e) World
```

[`Aligned`](../../../lean-vcv/MuSigRaw.lean) says the two tables agree
at every canonical address. The option on each side matters. Before
the first query both lookups must be empty.

```lean
def Aligned (id : String) (s : Store tail) (t : Table) : Prop :=
  ∀ h, t.1 (tag h) = (s (address id h)).map (fun v => reducedChallenge v.1)
```

<details>
<summary>Which part of the proof pays for replacing the draw?</summary>

[`compiled_check`](../../../lean-vcv/MuSigRawFork.lean) establishes
equality in distribution with the reweighted byte table. It includes
the case in which verification makes the first read. The comparison
with the original uniform bytes happens in `byte_gap`.

```lean
theorem compiled_check (id : String) (p : ByteProgram tail sp pk) :
    (fun x => x.verified) <$> main (wrap (compile id p)) =ᵈ
      Prod.fst <$> (simulateQ (byteHandler id tail) (p >>= verifyBytes id tail)).run ∅ := by
  rw [← check_managed]
  refine (Fork.simulateQ_uniformImpl_evalDistEq _).symm.trans ?_
  rw [simulateQ_map]
  change Prod.fst <$> play (compile id p >>= check) (∅,[]) =ᵈ _
  rw [compile,bind_map_left,play_bind,map_bind,simulateQ_bind,StateT.run_bind,map_bind]
  exact joint id p ∅ (∅,[]) (fun _ => rfl)

theorem byte_gap (id : String) (p : ByteProgram tail sp pk) (q : Nat)
    (cost : p.IsQueryBoundP (charge id tail) q) :
    Pr{let b ← game id p}[b = true] ≤
      Pr{let x ← main (wrap (compile id p))}[x.verified = true] + ↑(q+1) * drawEpsilon := by
  have bound : (p >>= verifyBytes id tail).IsQueryBoundP (charge id tail) (q+1) := by
    apply isQueryBoundP_bind cost
    rintro (_ | c) _ <;> simp [verifyBytes,ask,charge,SchnorrRoute.chargeRaw]
  let : MeasurableSpace (Bool × Store tail) := ⊤
  have gap := SchnorrRoute.liftRaw_run tail (onCell id) _ bound
  have eq := (compiled_check id p).prEvent_eq (· = true)
  simp only [prEvent_map] at eq
  rw [game,prEvent_map,eq]
  exact (prEvent_le_prEvent_add_measureETVDist _
    ((simulateQ (byteHandler id tail) (p >>= verifyBytes id tail)).run ∅)
    (fun z => z.1 = true) Measurable.of_discrete).trans (add_le_add le_rfl gap)
```

</details>

Use the same budget $L=u(q+1)+v+1$ as above, counting only canonical
challenge reads against the player limits. Even a read of a short
prefix counts. The loss is at most $L\delta$ for the entire first
run. The [draft proof](../specs/musig2-v1.md#proof-of-the-byte-experiment-bound)
specializes the replay bound to a peer with live sessions. Both
accepted traces carry a history with a fresh output. The two paths
may have different histories after the replay point.

Try this in `lean-vcv`. Compare the handler in `raw_trial` with the
random table in `game`. Then find where `drawPeer` samples the
player in the averaged theorem.

```lean
import MuSigRawLive
open P521.Spec.Security.MuSig.Live.RawChallenge
#print game
#check raw_trial
#check shared_trial
#print axioms shared_step_fixed
#print axioms shared_trial
#print drawPeer
#check raw_averaged_bound
#print axioms compiled_check
#print axioms raw_live_bound
#print axioms raw_averaged_bound
```

#### What if Bob guesses a nonce input?

Suppose Bob reads a prefix at the exact input Alice will use for her
first nonce. The input includes the seed and secret scalar. Here we
ask what happens **if** the inputs agree. We have yet to bound how
often Bob can arrange that event in this game.

With `.shared`, Bob's raw read, a later `Probe` and Alice's `Begin`
all consult the same byte table. Write $X(q)$ for the stored answer
at address $q$. For slots $j=1,2$ the signer computes

```math
k_j = \mathrm{int}(X(q_j)[0:98]) \bmod n.
```

Which bytes can Bob read if the first scalar reduces to zero?
Both responses stay in the table. The code reads the second slot
before `sampled` checks the residues. Rejection creates no handle.

```lean
def beginShared (tail : Nat) (id : String) (d : Nat) (g : Roster) (i : Nat)
    (m : Option Bytes) (st : State) : OracleComp (Source tail) (Reply × State) :=
  match st.seeds with
  | [] => pure (.rejected,st)
  | u :: more => do
    let s : Session := ⟨g,i,d,m,be 32 u.val⟩
    let next := {st with seeds := more}
    if s.valid then
      let x ← nonceDraw tail id m .first s.fields
      let y ← nonceDraw tail id m .second s.fields
      return install next (sampled s x y)
    else return (.rejected,next)
```

<details>
<summary>Why did the challenge budget stay the same?</summary>

The four nonce labels cannot parse as a challenge, even if the
payload contains the bytes of an otherwise valid challenge. The
budget counts only canonical challenge reads. A nonce query really
does read bytes, and their wide reduction stays in the experiment.

```lean
theorem nonce_cost (tail : Nat) (id : String) (m : Option Bytes) (j : Slot) (parts : List Bytes) :
    (nonceDraw tail id m j parts).IsQueryBoundP (charge id tail) 0 := by
  have away := other_domain id (label m j) 98 parts
    (by cases m <;> cases j <;> simp only [label] <;> decide) (by decide)
    (.inl (by cases m <;> cases j <;> simp only [label] <;> decide))
  simp [nonceDraw,charge,SchnorrRoute.chargeRaw,onCell,away]
```

</details>

Now compare the two fixed-stream results. `raw_trial` keeps the
earlier nonce cache and recovers the reply-only game. In shared
mode, `shared_step_fixed` identifies each reply and the updated state
with the draft's `start` and `attempt` or a direct profile read.
`shared_sessions_fixed` carries that equality through Bob's adaptive
commands, including his private memory. Finally, `shared_trial`
includes his last reads and the verifier.

<details>
<summary>Follow the last read in the fixed-stream proof</summary>

```lean
theorem shared_trial (id : String) (stream : Bytes → Raw tail) (d : Forgery.Key)
    (scope : Scope) (a : Peer (streamProfile id stream) tail σ) (steps : Nat) :
    let sp := streamProfile id stream
    simulateQ (streamHandler stream)
      (submit .shared sp d scope a steps >>= verifyBytes id tail) = (do
        let (log,mem) ← directSessions id stream d.val.val a steps [] a.initial ⟨∅,[],[]⟩
        let out ← simulateQ (streamHandler stream) (a.output log mem)
        simulateQ (fixed sp) (check (parse sp (compressed d.val.val) scope log out))) := by
  intro sp
  rw [submit,bind_assoc,simulateQ_bind,shared_sessions_fixed]
  apply bind_congr
  rintro ⟨log,mem⟩
  simp only [bind_assoc,pure_bind,simulateQ_bind]
  apply bind_congr
  intro out
  rw [← verification_read,view_fixed]
```

The last rewrite uses `verification_read` to express the verifier as
a challenge query, then `view_fixed` evaluates it with the same stream.

</details>

#### Which queries are still separate?

In the earlier experiment above we fix the roster and binding
hashes. The [online game](../../../lean-vcv/MuSigAGMLazyTrial.lean)
puts them in the same lazy table as the nonce and challenge queries.
A peer can read just 16 bytes and later ask for the full reply.

The [online reduction](musig2-security.md#what-does-the-online-bound-leave-open)
keeps first-use declarations and bounds private probe hits, seed
collisions and the bias of the nonce draws. We still need to bound
dependent signature equations and establish solver efficiency. These
are ideal-oracle statements. The choice of SHAKE256 and the freshness
rule still require separate arguments.

## Replay and check the boundary

From `lean-vcv`, compare the two HD theorems. Look for the sibling
budget in the second statement. Then check which axioms Lean used.

```sh
lake env lean --stdin <<'EOF'
import Security
open P521.Spec
#check HDOracle.hardened_162
#check HDOracle.Multi.hardened_162
#print axioms SchnorrAdapter.wire_euf_cma
#print axioms HDOracle.Multi.hardened_162
#print axioms HDOracle.Multi.hardened_dlog
#print axioms HDOracle.Multi.master_reject
#print axioms Security.schnorr_reject
#print axioms Security.MuSig.fresh_success
#print axioms HDOracle.Multi.master_wire_gap
#print axioms HDOracle.Multi.master_hardened
#print axioms HDOracle.Multi.wire_hardened
#print axioms HDOracle.Multi.shared_hardened
#print axioms HDOracle.Multi.walkLog_trace
#print axioms HDOracle.Multi.shared_tree
#print axioms Security.MuSig.adaptive_transcript
#print axioms Security.MuSig.play_replay
#print axioms Security.MuSig.fresh_replay_bound
#print axioms Security.MuSig.support_iff_replays
#print axioms Security.MuSig.fresh_outside
#print axioms Security.MuSig.session_support
#print axioms Security.MuSig.start_rejection_support
#print axioms Security.MuSig.finish_rejection_support
#print axioms Security.MuSig.session_replay
#print axioms Security.MuSig.rejected_finish_iff
#print axioms Security.MuSig.transcript_authorized
#print axioms Security.MuSig.Authorized.retry
#print axioms Security.MuSig.Authorized.equation
#print axioms Security.MuSig.session_authorized
#print axioms Security.MuSig.Forgery.ordered_split
#print axioms Security.MuSig.Forgery.cached_ordered_le
#print axioms Security.MuSig.AggregateFork.Candidate.wins_iff
#print axioms Security.MuSig.AggregateFork.candidate_bound
#print axioms Security.MuSig.ShareFork.success_le_dlog
#print axioms Security.MuSig.TranscriptFork.recorded_wins
#print axioms Security.MuSig.TranscriptFork.success_le_dlog
EOF
```

The [manifest](../../../lean-vcv/lake-manifest.json) pins VCVio and
its dependencies. This workspace builds the shared P-521 definitions
under Lean 4.36.0. The separate Go and arithmetic proofs use Lean 4.34.1.

Pick a theorem above and find its name in [Security.lean](../../../lean-vcv/Security.lean).
Some shared source theorems, including `normal_recover_parent`, also
have an audit at the end of their defining module. Each audit follows
the theorem’s dependencies and rejects axioms outside
`propext`, `Classical.choice` and `Quot.sound`. Then read the binders
above `:= by`. A query limit, a nonzero scalar, or a hypothesis about
encodable inputs remains a condition on the conclusion even when the
audit passes. None of these experiments proves that concrete SHAKE256
implements a random oracle.
