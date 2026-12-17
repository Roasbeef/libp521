---
title: Following a MuSig2 forgery through the proof
type: walkthrough
updated: 2026-12-16
sources: [lean-vcv/MuSigAGMDraw.lean, lean-vcv/MuSigAGMStages.lean, lean-vcv/MuSigIndividual.lean, lean-vcv/MuSigPublicFork.lean, lean-vcv/MuSigChecked.lean, lean-vcv/MuSigTwoRuns.lean, lean-vcv/MuSigPools.lean, lean-vcv/MuSigBindingCollision.lean, lean-vcv/MuSigMarginal.lean, lean-vcv/MuSigReservationBridge.lean]
---

# Following a MuSig2 forgery through the proof

Alice publishes a nonce pair. Bob chooses his keys, requests shares,
and submits a signature for a group that includes Alice. Can he sign a
message for which Alice never released a share under that aggregate key?

**The full question is open.** Our [one-history proof](#what-if-bob-uses-both-points-alice-published)
lets Bob use published nonce points in his keys. The experiments
differ in what we give the solver.

| Experiment | What Lean proves | What the experiment has |
|---|---|---|
| [No signing requests](../../../lean-vcv/MuSigPublicFork.lean) | A successful forgery gives a solver for the discrete log of Alice's point, with quantified loss. | Alice's public point. Bob picks the roster before seeing its scalar weights. |
| [Live reservations](../../../lean-vcv/MuSigIndividual.lean) | For a designated final roster, replay can isolate Alice's scalar even when her weight is one. | The experiment uses Alice's **secret** to answer signing requests. |
| [Simulated signing](../../../lean-vcv/MuSigChecked.lean) | For supplied nonce pairs, a public simulator handles adaptive requests with a bounded algebraic log oracle. | Public challenges. The peer's goal here is to return Alice's scalar. |
| [One history](../../../lean-vcv/MuSigAGMDraw.lean) | A represented forgery gives a one-more log solution unless the signature equation depends on the signing rows. | A public key, independent pairs and a fixed profile for each run. Bob supplies representations at submission. |

Lean proves probability comparisons. Interpreting a small success
probability as security requires a hardness assumption for an efficient
solver. Ordinary discrete log applies to the first row. The last two
use one-more discrete log experiments. For that interpretation the
challenges must have the stipulated random distribution. The theorem
allows other input distributions too, including easy ones.

Run `cd lean-vcv && lake build Security`. Save any Lean block below as
a file and run `lake env lean` on it from that directory.

## What exactly did Bob forge?

In the [reservation game](vcvio.md#what-if-alice-publishes-first) a
released share spends freshness for the final packed key and message.
This applies across lists of signers and tweaks. An unsuccessful
attempt consumes the handle without spending message freshness.

Suppose two accepting histories give the same aggregate $Q$, message
and nonce $R$, but distinct challenges. Subtract their equations.

$$
sG=R+eQ,\qquad s'G=R+e'Q,\qquad
zG=Q,\quad z=(s-s')(e-e')^{-1}\pmod n.
$$

Did we just find Alice's scalar? Look at the [actual roster
calculation](../../../lean-vcv/MuSigRosterEquation.lean).

$$
Q=\sum_i a_iP_i+TG,\qquad T=\sum_j t_j\pmod n.
$$

The challenge commits to $Q$. It need not identify the roster or the
tweaks. The replay records the public offsets with each submission
outside the challenge. [`both_rosters`](../../../lean-vcv/MuSigDeTweak.lean)
subtracts each history's own $T$ from $z$. The two base aggregates can
differ. This step works before we designate a roster.

```lean
import Security
open P521.Spec.Security.MuSig.Live.RawChallenge.Reservations
#check build_equation
#print Replay.baseLog
#check Replay.both_rosters
#print Replay.focus
```

## What if Alice is second?

The [weight experiment](../../../lean-vcv/MuSigWeightFork.lean)
counts wins for one ordered list. The peer sees the scalar weights.
It can still choose intermediate rosters, bind reservations, request
shares and choose the final tweaks. A submission for a different
final list fails the experiment.

Let $X=xG$ be Alice's key. Write $z_u$ for a base aggregate log
after subtracting its public offset. Sample two independent nonzero
scalars $u,v$ and reuse the same initial weight vector.

* If Alice's coefficient is random, add $u$ to it in one run and
  $v$ in the other. Then $z_u-z_v=(u-v)x$.
* If Alice is second, her coefficient stays one. Multiply **all the
  other weights** by $u$ or $v$. For the unknown contribution $B$
  from the other signers, $z_uG=X+uB$ and $z_vG=X+vB$.

<details>
<summary>Which combination cancels the other signers in the second case?</summary>

$$
(vz_u-uz_v)G=(v-u)X.
$$

Both settings preserve the uniform weight distribution. The two
runs share the original vector. Squaring the average success
probability uses a second-moment bound. Equal perturbations cost
$1/(n-1)$. We never ask Bob for the other signers' secret keys.

</details>

```lean
import Security
open P521.Spec.Security.MuSig
#check WeightFork.bound
#check WeightFork.reduced_bound
#check Live.RawChallenge.Reservations.Replay.reduced_individual_bound
#check Live.RawChallenge.Reservations.Replay.PublicFork.dlog_bound
```

Let $k$ be the roster length, $c$ the number of moves, $q$ the
per-move budget for probes that route to a challenge and $q_o$ the
submission budget. Set $Q_c=c(q+1)+q_o$. If $p$ is the win probability
and $\delta$ the [one-draw distance](../specs/packed.md#why-66-bytes),
write

$$
\varepsilon=\max(0,p-k\delta-(Q_c+1)\delta),\qquad
F=\varepsilon\max\left(0,\frac{\varepsilon}{Q_c+1}-\frac1n\right).
$$

The live bound is $F^2\leq\Pr[\mathrm{isolate}\ x]+1/(n-1)$.
These bounds count probabilities and queries. Solver runtime remains open.
The [weight draw proof](../../../lean-vcv/MuSigWeightDraw.lean)
charges $k$ independent reductions, conservatively counting the
unused second coordinate. [`withWeights`](../../../lean-vcv/MuSigWeightProfile.lean)
programs the target's weight inputs while preserving the list digest.
A raw probe at a weight address still uses a separate table. These
are scalar inputs to the game, so the theorem does not give a joint
distribution for the weights and the bytes a probe can observe.

Set $c=0$. [`PublicFork.solver`](../../../lean-vcv/MuSigPublicFork.lean)
can now run both forks given just $X$. Bob chooses the roster after
seeing the packed key and before seeing the weights. The public bound
uses an upper bound on $k$ and averages over the discrete-log
experiment's uniform scalar. The identity cannot yield a wire forgery.

## Can we avoid replaying the weights?

Suppose the proof is also given representations $P_i=\alpha_iG+\beta_iX$
fixed before the weights. Alice's own pair of coefficients is $(0,1)$.
Set $A=\sum_i a_i\alpha_i$ and $B=\sum_i a_i\beta_i$. One aggregate
fork suffices since $z-T=A+Bx$. For uniform weights the chance of
$B=0$ is at most $1/n$. If only the fixed position contributes to $B$,
then $B=1$. [`affine_bound`](../../../lean-vcv/MuSigIndividual.lean)
therefore replaces $F^2$ by $F$ and the collision term by $1/n$.

```lean
import Security
open P521.Spec.Security.MuSig
#print AffineFork.Represents
#check AffineFork.zero_bound
#check Live.RawChallenge.Reservations.Replay.affine_bound
```

This is a restricted basis. A signer choosing keys after seeing
Alice's nonce pair may also use those points. The proof requires the
coefficients as inputs. It gives no efficient way to obtain them.

## What if Bob uses both points Alice published?

Suppose Alice publishes $(U_i,V_i)=(u_iG,v_iG)$ before Bob chooses
his key. Bob could send $P=3G+X+2U_i-V_i$, where $X=xG$ is Alice's
key. The earlier two-coefficient argument has no place to put the
$2$ and the $-1$.

For the two-nonce case we follow the algebraic group model in
[Theorem 2 and Lemma 3 of the MuSig2 paper](https://eprint.iacr.org/2020/1261).
Bob supplies the coefficients he used to form a point. Nobody has
to infer them from its encoding. Our [submission check](../../../lean-vcv/MuSigAGMGame.lean)
checks these representations for the other keys and the final nonce.
A coefficient on a pair that Alice never published must be zero.
We still need to enforce this at the **first oracle read** of each
point, which can come well before submission.

Write $Q$ for the final tweaked aggregate key, $R$ for the signature
nonce, and $e$ for the challenge. Expand the right side of verification
in the basis Bob has seen.

$$
sG=R+eQ=cG+dX+\sum_i(A_iU_i+B_iV_i).
$$

The [point proof](../../../lean-vcv/MuSigAGMPoints.lean) uses the
packed verifier. It replaces Alice's slot with $X$, keeps the second
roster weight at one and includes the additive tweak in $c$. The
public simulator gets $X$ and a tape of pairs. It can answer a
successful signing request by asking for the log of
$U_i+b_iV_i+h_iX$, where $b_i$ is the binding coefficient and $h_i$
is Alice's weight times that session's challenge. Call the answer
$z_i$. Subtract $A_i z_i$ for each row.

$$
s-c-\sum_i A_i z_i =
\left(d-\sum_i A_i h_i\right)x+\sum_i(B_i-A_i b_i)v_i.
$$

Try setting $A_i=2$ and $B_i=-1$. The coefficient on $v_i$ is
$-1-2b_i$. If it survives, the solver can leave $v_i$ out of its
log queries and solve for it here. A nonzero coefficient on $x$
works just as well.

```lean
import Security
open P521.Spec.Security.MuSig.AGM
#check Form.wins_eval
#print residual
#check eliminate
#check dependent_iff
```

For the rest of the one-history argument, $q$ counts moves.
The solver gets $2q+1$ target points. It spends one
query per pair, including pairs for which it fills in a private row
after the run. For an unused pair it chooses $b_i=1$ when $B_i=0$
and $b_i=0$ otherwise. Either choice preserves any nonzero contribution
from that pair. These private answers never go to Bob. Another $q$
queries give all but one of $x,v_1,\ldots,v_q$. Substitution recovers
the missing coordinate and then every $u_i$.

```lean
import Security
open P521.Spec.Security.MuSig.AGM.Single
#check recorded_exact
#check dependent_released
#check solver_cost
#check solver_correct
#check reduced_game_bound
```

Let $W$ mean that the signature wins the aggregate freshness game and
the representations check out. Let $D$ mean that every coefficient
on the right vanishes. The [one-history bound](../../../lean-vcv/MuSigAGMDraw.lean)
changes only the distribution of the $2q$ nonce scalars. Both games
sample a uniform nonzero key and, independently, the same joint
distribution of profiles and peer strategies. With $\delta$
the statistical distance for one reduced 66-byte draw, we get

$$
\Pr_{\mathrm{reduced}}[W]\le
\Pr_{\mathrm{uniform}}[\mathrm{Solved}]
+\Pr_{\mathrm{uniform}}[W\land D]+2q\delta.
$$

The first term is where we would use one-more discrete log hardness.
Lean checks the query count. A runtime bound is still needed. The
second term is why a successful reduction on independent rows alone
doesn't finish the proof.

## Can Bob pick the rows after seeing the challenge?

In [one experiment](../../../lean-vcv/MuSigAGMStages.lean) he can.
Think of the available pairs $(b_i,h_i)$ as entries in a table.
Here's the order of events. In this experiment $p$ and $r$ count
binding reads.

1. Start with $m$ entries and $k$ represented keys, including Alice.
   Draw independent 66-byte weight replies. Bob sees the full bytes.
2. Allow $p$ adaptive binding reads. Bob chooses a nonempty table of
   $\ell$ entries, a nonce representation and a tweak. Each entry must
   be old or use a newly read binding. Within each table, equal $b_i$
   values must give equal $h_i$ values.
3. Draw the challenge and allow $r$ more binding reads. Bob can use
   entries from the second table. For a binding first read in this
   last step, he can choose **any** $h_i$.

We bound the probability that some allowed assignment of rows makes
every residual coefficient zero. Only slots with $A_i \ne 0$ need
an entry. Otherwise the slot contributes nothing to the key equation
and dependence already requires $B_i=0$.

For a fixed slot and table entry, the equation $B_i-A_i b_i=0$
is affine in the challenge. If its slope is nonzero, at most one
challenge works. If both parts vanish separately, the binding fixes
the contribution to the key equation wherever the first coefficient
is nonzero. We can charge one more root for that equation. A similar
argument applies when we draw the weights. This lets us count
slot-entry pairs instead of all assignments of entries to slots.

```lean
import Security
open P521.Spec.Security.MuSig.AGM
#check released_address_ne
#check Late.newHit_bound
#check Menu.weight_menu_bound
#check Menu.challenge_menu_bound
#check Menu.raw_report
#check Menu.rank_failure_explained
#check Menu.staged_bound
```

Write $\rho=129/256^{66}$ for the largest probability of any one
residue. The bound for this experiment is

$$
\frac{qm+1}{n}+k\delta+pq\rho+(q\ell+1)\rho+rq\rho.
$$

The terms pay for the weights, their reduction, intervening reads,
the challenge and later reads. A cache hit costs no new draw.
[Aggregate freshness](../../../lean-vcv/MuSigAGMOrder.lean) rules out
a released share at the final challenge address. Bob may already have
probed that address himself.

**Where the two theorems meet.** Given matching bytes at the draft's
weight and challenge addresses, `raw_report` recovers the exact
signature row used above. Then `rank_failure_explained` says that
if the table covers the issued rows, rank failure gives an explanation
using those entries. We haven't proved that a live execution supplies
these tables in this order. We can't substitute the last bound for
$\Pr[W\land D]$ yet.

The remaining sections follow the earlier replay argument. The
one-history solver above never rewinds Bob.

## Who answers Alice's signing requests?

The [original MuSig2 paper](https://eprint.iacr.org/2020/1261)
uses the random oracle model with the algebraic group model for
two-point nonces. [BIP 327](https://bips.dev/327/#choosing-the-size-of-the-nonce)
explains why the nonce count matters. Two different uses of algebra
enter the proof. The peer's representations restrict how it forms
points. The solver's algebraic one-more discrete log queries describe
each requested point in terms of public challenges.

Give the solver $X$ and $h$ pairs $(U_i,V_i)$. It has $2h+1$ target
logs and at most $2h$ log queries. For a valid signing request with
binding $b$ and weighted challenge $a e$, it requests the log of

$$
U_i+bV_i+(a e)X.
$$

[`reserve_exact`](../../../lean-vcv/MuSigOracleShare.lean) relates
that reply to the draft's `claim` and `attempt` for a matching
reservation. Rejection needs zero queries. [`compile_exact`](../../../lean-vcv/MuSigChecked.lean)
extends the comparison to adaptive claim-and-sign requests, consuming
the handle on failure too. This game starts with the pairs supplied.
Each request supplies an already formed roster. The proof checks
the slot and signing inputs against that record. It does not construct
the roster or sample the secret nonce transcripts.

```lean
import Security
open P521.Spec.Security.MuSig.OMDL
#print Linear.point
#check SigningRequest.reserve_exact
#check Checked.compile_exact
#check Checked.success_eq
#check solver_cost
```

**Try the budget.** Once the peer returns $x$, how many additional
queries does a pair need?

| Independent share equations already answered | Additional queries | Reason |
|---|---:|---|
| 0 | 2 | Both nonce logs remain unknown. |
| 1 | 1 | One more log determines the other using the share and $x$. |
| 2 | 0 | Distinct bindings give two independent equations. |

## What happens when we rewind?

A rewind belongs to the proof. It never authorizes an application to
reuse a nonce. Exact repeats can use the cached answer. Two equations
with the same binding but different weighted challenges conflict.
After two independent equations the simulator accepts only exact
repeats.

```lean
import Security
open P521.Spec.Security.MuSig.OMDL
#check Replay.rejected_iff
#check Replay.reduced_loss
#print TwoRuns.Compatible
#check TwoRuns.cost
#check TwoRuns.success_bound
```

[Two adaptive runs](../../../lean-vcv/MuSigTwoRuns.lean) each start
with fresh handle permissions but share a single equation table and
the same $2h$ query budget. The second can depend on the first scalar
output. The bound charges the probability of an incompatible pair of
real histories. [For one independently redrawn binding](../../../lean-vcv/MuSigOMDLReplay.lean),
the conflict costs at most $1/n$ for a uniform scalar or $129/256^{66}$
for a reduced draw. A previously queried or adaptively selected address
need not have that fresh law.

## Which list did Bob choose?

Suppose we track two possible final lists, $[A,B]$ and $[B,A]$.
Bob can still pick one after Alice replies. We record the list he
actually submits alongside the verification bit. For any finite
family $S$, the [partition proof](../../../lean-vcv/MuSigMarginal.lean)
gives

$$
p = p_{\mathrm{outside}} + \sum_{L\in S} p_L.
$$

Here $p_L$ counts wins **and** a submission for $L$. If $S$ is
nonempty, at least one list accounts for $(p-p_{\mathrm{outside}})/|S|$
or more. Both terms come from the same experiment. This bound can
be weak when Bob has many possible lists. It doesn't give an
efficient way to find the best list.

```lean
import Security
open P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Replay
#check accepted_partition
#check marginal_focused_bound
#print programmingLoss
#check marginal_individual_bound
```

We can replay the challenge for that list. For the individual signer
bound, each list in $S$ must contain Alice's key exactly once and
have no duplicate keys. We use the same opponent for every weight
vector. We replace the fixed profile's weights by random draws.
`programmingLoss` measures how much that replacement lowers the chance
of winning for the list. We haven't proved that loss is small.

## Can we simulate four histories?

Here $q$ counts moves per history. Give each weight setting $q$
public pairs. Its two challenge histories
share those pairs. The two settings share Alice's public key and use
disjoint positions in one table. That gives us $4q+1$ target logs and
[at most $4q$ queries](../../../lean-vcv/MuSigPools.lean). If Bob saw
a pair before choosing the roster, we still have to show which histories
must agree on that pair. Assigning it a fresh position could change his
choice.

[The reservation interpreter](../../../lean-vcv/MuSigReservationBridge.lean)
assigns one pair to each move in reverse index order. Only a publication
uses its pair. If the first publication fails and the next succeeds, Bob
gets handle zero. The two attempts used different positions. The public
book keeps the position behind each handle so that a later signing
request uses the right pair.

```lean
import Security
open P521.Spec.Security.MuSig
open Live.RawChallenge.Reservations.Bridge
#check supplied_eq_reserve
#check compile_exact
#check four_histories
#check OMDL.Pools.cost
#check OMDL.Pools.success_bound
```

Fix the profiles, pairs and rules for choosing each move from the log.
Assume $x \ne 0$ and compatible equations within each pool.
Then the solver recovers every target log if and only if joining
the four script outputs returns $x$. The second execution in each pair
can depend on the first one's scalar output. A complete replay may
need more information, including the oracle queries made along the way.

## Does a repeated probe cost another draw?

No. The [binding table](../../../lean-vcv/MuSigBindingCollision.lean)
stores all 66 bytes on the first read. Bob can inspect previous draws
before choosing the next address. With $k$ reads, the chance that
distinct addresses give equal reduced bindings is at most

$$
\binom{k}{2}\frac{129}{256^{66}}.
$$

```lean
import Security
open P521.Spec.Security.MuSig.OMDL.Binding
#check collision_bound
#print Recorded
#print SameAddress
#check conflict_bound
```

To apply this bound we must show where each signing equation read
its binding. Two histories can read the **same** address. Then equal
bindings are certain, and the proof separately charges the case where
the weighted challenges differ.

## What would finish the argument?

The algebraic proof needs a simulation of the shared byte oracle.
Record representations when points first appear, including raw probes.
Preserve the nonce pairs Bob saw before choosing a roster. Derive the
two tables from those reads, account for inconsistent entries and
early queries, and charge Bob's choice of the target roster and
challenge. We also need an efficient solver and a precise statement
of the hardness assumption for its challenge distribution.

The earlier replay route instead needs to preserve those observations
across forks and account for changing weights and repeated addresses.
The [open questions](../open-questions.md#musig2) track both routes.
