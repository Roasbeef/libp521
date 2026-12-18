---
title: Adaptor signature security, work in progress
type: verification
updated: 2026-12-15
sources: [docs/wiki/specs/adaptor.md, lean/AdaptorGroup.lean, docs/wiki/sources/references.md]
---

# Adaptor signature security, work in progress

## One packed nonce, two accepted responses

Start with the [draft 6 protocol](../specs/packed.md#adaptor-signatures).
Suppose you have a pre-signature $(C(R),s')$ for $T$ and a signature
$(C(R),s)$ for the same key and message. After expanding the final signature, the same 66 bytes identify
the same point and enter the same challenge. The two verifiers give

$$
s'G-eP=R-T,\qquad sG-eP=R.
$$

Subtract. The common terms cancel and $(s-s')G=T$. There is no case
split on the sign of $R$. The executable extractor checks that the
difference is nonzero and encodes the supplied $T$ before returning it.

[AdaptorPair.lean](../../../lean-vcv/AdaptorPair.lean) checks this
argument from the executable Lean verifiers. `pre_equation` also proves
that $R\ne T$. The theorem `extract_wire` goes through the byte parser
and the final equality check in [`extract`](../../../lean/Adaptor.lean).
Try the following after building `Security` in `lean-vcv`.

```lean
import Security
open P521.Spec.Security.AdaptorPair

#print wins
#check extract_wire
#check success_le_dlog
```

In this experiment, the player receives a random point $T=tG$ and
chooses the verification key, message, one nonce and both responses.
The player receives no signing or pre-signing oracle. The identity has
no wire encoding and cannot win. The theorem bounds the player's success
by the success of a discrete-log solver using the same player.

## What if the player can request signatures?

In [the adaptive game](../../../lean-vcv/AdaptorAdaptive.lean), the
experiment samples a nonzero signing key. The player sees the packed
public key and can ask for ordinary signatures or pre-signatures with
chosen messages, auxiliary bytes and adaptor inputs. The player chooses
one challenge message and auxiliary input before seeing the random
adaptor point and the result of pre-signing. Both APIs remain available
afterwards. Even a failed ordinary request for the challenge message
costs freshness.

```lean
import Security
open P521.Spec.Security.AdaptorAdaptive
#print play
#print Trial.completes
#check extract_fails_iff
#check Trial.residual
#check completion_bound
```

Try changing only the nonce in the player's final answer. Suppose
the answer still verifies. The two challenges can now differ, so
subtraction need not cancel the public key term. `extract_fails_iff`
proves that for two accepted inputs the executable extractor fails
exactly when the packed nonces differ.

Write $C$ for a fresh, verified completion after successful issuance
and $F$ for failure of `extract` on that pair. The solver samples the
signing key, so it can answer both APIs using the real algorithms.
It receives $T$ without its scalar. `completion_bound` proves

$$
\Pr[C]\leq\Pr[\mathrm{DLog\ solver\ succeeds}]+\Pr[C\land F].
$$

We have no small bound on the last term. The theorem also leaves
pre-signature forgery and adversary-chosen challenge points open.

The [five internal Goose contracts](coverage.md#adaptorgo) and
[seven public contracts](coverage.md#presignaturego) follow the Go
implementation through parsing, verification, completion and extraction.
Connecting their projective results to the two executable Lean verifiers
in this experiment remains open.

## Historical draft 1 analysis

The rest of this page describes the
[x-only profile](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a).
Use that revision for the older equations and proof status.

We follow the properties defined by Aumayr, Ersoy, Erwig, Faust,
Hostáková, Maffei, Moreno-Sanchez and Riahi in "Generalized Channels
from Limited Blockchain Scripts and Adaptor Signatures" (ASIACRYPT
2021). We cite them from memory and have not re-read the paper for
this page, so the exact game definitions below are our paraphrase.
Check them against the paper before relying on any statement here.

An adaptor signature scheme is defined relative to a hard relation, here
$\{(T,t) : T=tG\}$ on P-521, and an ordinary signature scheme, here
[P521-Schnorr](../specs/schnorr.md). The properties are:

| Property | Informal statement |
|---|---|
| Pre-signature correctness | An honest pre-signature under $T$ passes `PreVerify`, completes with $t$ to a signature that `Verify` accepts, and extraction from the pair returns a witness for $T$. |
| Pre-signature adaptability | Any pre-signature that passes `PreVerify` under $T$, completed with any $t$ such that $tG=T$, gives a signature that `Verify` accepts. |
| Existential unforgeability (aEUF-CMA) | An adversary with signing and pre-signing oracles, given a pre-signature on a fresh message $m^\ast$ under a challenge $T^\ast$ whose witness it does not know, cannot output a valid signature on $m^\ast$. |
| Pre-signature unforgeability | The same adversary cannot output a pre-signature on $m^\ast$ that passes `PreVerify`. Some papers fold this into the previous row. |
| Witness extractability | An adversary with the same oracles, given a pre-signature on $m^\ast$ under a $T^\ast$ it chose, cannot output a valid signature on $m^\ast$ from which `Extract` fails to recover a witness for $T^\ast$. |

## What is argued and what is checked

| Property | Status | Where |
|---|---|---|
| Pre-signature correctness | Group equations machine checked. Byte-level step argued. Vectors replayed. | [`presign_equation`, `completed_equation`, `extract_scalar`](../../../lean/AdaptorGroup.lean) |
| Pre-signature adaptability | Group equation machine checked for every response satisfying the pre-verification equation. Byte-level step argued. | [`adapt_equation`](../../../lean/AdaptorGroup.lean) |
| Witness extractability, algebraic core | Machine checked: for the same key, challenge and nonce point as a response satisfying the pre-verification equation, any response satisfying `Verify`'s equation yields a witness. | [`extract_equation`](../../../lean/AdaptorGroup.lean) |
| Witness extractability, game | Argued below as a reduction to unforgeability. Not checked. | This page |
| aEUF-CMA | Open. Sketch only. | This page |
| Pre-signature unforgeability | Open. | This page |
| Go matches the draft | Tested on vectors and random cases. No Goose proof of any adaptor function. | [Go tests](../../../schnorr/presignature_test.go), [coverage](coverage.md#adaptorgo) |

Every theorem named above passes the build's axiom check, which allows
only `propext`, `Classical.choice` and `Quot.sound`. None uses `sorry`.

### From the group equation to Verify

The checked theorems end at $sG-eP=\epsilon(R)R$ for the nonce point
$R$ carried by the pre-signature. `Verify` accepts when that point is
finite, has even y and has x coordinate equal to the first 66 signature
bytes. The argument for each condition, not checked in Lean:

* $R$ is finite because `PreVerify` unpacked it from a compressed
  encoding.
* $-R$ has the x coordinate of $R$. If $R$ has odd y then $y(R)\ne 0$,
  and $p-y(R)$ is even because $p$ is odd. So $\epsilon(R)R$ has even y.
* The completed signature's first 66 bytes are $X(R)$ copied from the
  pre-signature, and $e$ hashes exactly those bytes with $pk$ and $m$.
  So the challenge in the checked equation is the one `Verify` computes.

The parity argument is the one [lift_recovers](../../../lean/Coordinates.lean)
and `parity_flip` already make for the Schnorr verifier. Connecting it
to these theorems is open work.

### Witness extractability from unforgeability

Suppose the adversary outputs a signature $(r,s)$ on $m^\ast$ that
`Verify` accepts, and the pre-signature it was given carries $R$.

* If $r=X(R)$, the signature's nonce point is the even lift of $r$,
  which is $\epsilon(R)R$. Both equations use the same challenge. By
  `extract_equation`, $\epsilon(R)(s-s')$ is a witness for $T^\ast$.
  `Extract` computes exactly this and checks it against $T^\ast$, so it
  succeeds.
* If $r\ne X(R)$, the signature uses a nonce the adversary chose. The
  adversary has produced a valid signature on $m^\ast$ that is not a
  completion of the pre-signature it saw. Ruling this out is an
  unforgeability statement in which the adversary also knows the
  witness of $T^\ast$, which is stronger than aEUF-CMA as stated
  above. In published Schnorr adaptor proofs this case reduces to
  ordinary Schnorr unforgeability with a simulated pre-signing oracle.
  We have not written that reduction for this profile.

### Sketch of unforgeability

The standard approach, which we have not carried out, simulates the
pre-signing oracle without the key. Pick $s'$ and $e$ uniformly and a
sign $\delta=\pm1$. Set $R=\delta(s'G-eP)+T$ and keep it only if
$\epsilon(R)=\delta$, retrying otherwise. Then program the challenge
oracle to return $e$ at $(X(R),pk,m)$. The kept tuple satisfies the
pre-verification equation. A forgery on $m^\ast$ then splits into two
cases. If its nonce coordinate is $X(R^\ast)$ from the challenge
pre-signature, the challenge there was programmed and cannot be forked,
but `extract_equation` turns the forgery into the discrete log of
$T^\ast$, which breaks the hard relation. Otherwise the forgery feeds a
forking argument as for P521-Schnorr itself. The items that
differ from textbook Schnorr adaptor proofs and need their own care:

* Keys and nonces are sign-normalized and x-only, and the pre-signature
  carries the full point $C(R)$.
* The challenge is a 98-byte expansion reduced modulo n, not a uniform
  scalar.
* Nonces are derived deterministically from a masked key, $C(T)$ and the
  message under the tag `schnorr/adaptor/nonce`, separate from
  `schnorr/nonce`. A proof has to treat that derivation as a random
  oracle and bound collisions with the signing tag.
* The adversary chooses $T$ in each pre-signing query, including points
  related to the key or to earlier nonces.

## Lemmas that exist elsewhere

Draft pull request 1 on branch `proofs/rom-security` proves random
oracle reductions for the existing protocols in a separate `lean-vcv`
workspace. Its README describes a reduction of P521-Schnorr
unforgeability to discrete log with sign-normalized nonces
(`NormalizedSchnorr.lean` and `P521Schnorr.lean`), a bound on the
wide challenge reduction (`P521WideChallenge.lean`) and transcript
injectivity (`SecurityTranscript.lean`). An adaptor unforgeability
proof would naturally reuse them. This branch is based on `main`, where
those files do not exist, so we have not copied them. Once that work
lands, the simulation of the pre-signing oracle above is the next step.

## Open items

1. State aEUF-CMA and witness extractability as games in the same
   framework as the Schnorr reduction, after pull request 1 lands.
2. Write the pre-signing simulator for both parities and the
   programmed challenge, and bound the failure of programming.
3. Treat the adaptor nonce derivation as a random oracle and bound
   collisions with `schnorr/nonce` and across adaptor points.
4. Check the byte-level acceptance argument above in Lean, from
   `adapt_equation` to `verify` on the completed bytes.
5. Add Goose proofs of `Profile.PreSign`, `Profile.PreVerify`, `Adapt`, `Profile.AdaptVerified`
   and `Extract` against the draft.
6. Re-read Aumayr et al. and correct the paraphrased definitions.

[Adaptor draft](../specs/adaptor.md) · [Proof inventory](overview.md) · [Open questions](../open-questions.md)
