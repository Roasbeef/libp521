---
title: Following a MuSig2 forgery through the proof
type: walkthrough
updated: 2026-12-15
sources: [lean-vcv/MuSigIndividual.lean, lean-vcv/MuSigPublicFork.lean, lean-vcv/MuSigChecked.lean, lean-vcv/MuSigTwoRuns.lean]
---

# Following a MuSig2 forgery through the proof

Alice publishes a nonce pair. Bob chooses his keys, requests shares,
and submits a signature for a group that includes Alice. Can he sign a
message for which Alice never released a share under that aggregate key?

**The full question is open.** We have three narrower results. It
matters which inputs the reduction receives.

| Experiment | What Lean proves | What the experiment has |
|---|---|---|
| [No signing requests](../../../lean-vcv/MuSigPublicFork.lean) | A successful forgery gives a solver for the discrete log of Alice's point, with quantified loss. | Alice's public point. Bob picks the roster before seeing its scalar weights. |
| [Live reservations](../../../lean-vcv/MuSigIndividual.lean) | For a designated final roster, replay can isolate Alice's scalar even when her weight is one. | The experiment uses Alice's **secret** to answer signing requests. |
| [Simulated signing](../../../lean-vcv/MuSigChecked.lean) | For supplied nonce pairs, a public simulator handles adaptive requests with a bounded algebraic log oracle. | Public challenges. The peer's goal here is to return Alice's scalar. |

Lean proves probability comparisons. Interpreting a small success
probability as security requires a hardness assumption for an efficient
solver. Ordinary discrete log applies to the first row. The last row
uses a one-more discrete log experiment. For that interpretation the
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

## What would finish the argument?

We still need to derive these simulator inputs from the live byte
experiment. In particular, a proof must account for the shared XOF
addresses, preselected and repeated binding probes, the choice of
target roster and how many signing equations the actual forks need.
Two challenge forks under different weight settings can produce more
than two histories. The two-run result alone cannot pay for all of them.
The [open questions](../open-questions.md#musig2) track that work.
