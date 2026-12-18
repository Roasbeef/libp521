---
title: MuSig2 with a 256-bit Schnorr challenge
type: walkthrough
updated: 2026-12-17
sources: [lean-vcv/MuSigFork.lean, lean-vcv/MuSigRawFork.lean, lean-vcv/MuSigRawLive.lean]
---

# What changes for MuSig2 when we shorten the challenge?

Suppose Alice and Bob sign for the aggregate key $Q$. Bob can ask
the hash oracle questions before choosing his key and between rounds.
He might even ask for the challenge before Alice does. Can we still
replay his session with a different challenge and prove a probability
bound on the result?

**Yes, for the aggregate key.** The replay proof still works with
32-byte challenges. It doesn't prove that a malicious cosigner who
forges can be used to recover Alice's individual key.

For the single-signer case, start with [the two guessing
probabilities in the Schnorr proof](schnorr-short.md).

## Which scalar gets shorter?

Write $a_i$ for Alice's key coefficient, $d_i$ for her secret and
$b$ for the nonce binding coefficient. Her [partial signature](../../../internal/curve/musig.go)
is

$$
s_i = k_{i,1} + b k_{i,2} + e a_i d_i \pmod n.
$$

Only $e$ changes width. Both secret nonces, $b$ and the hashed key
coefficients still use 66-byte draws. The verifier of a **final**
signature can use a shorter point multiplication for $eQ$. The
verifier of Alice's share still has to account for the full-width
product $e a_i \bmod n$.

For a fixed nonzero $a_i$, multiplying by $a_i$ is injective modulo
$n$. Each target $t$ has at most one preimage among the $2^{256}$
possible challenges. [`weighted_hit`](../../../lean-vcv/MuSigFork.lean)
makes the order of choices explicit.

```lean
theorem weighted_hit (a target : Scalar) (ha : a ≠ 0) :
    Pr{let e ← $ᵗ E}[embed e * a = target] ≤ ((2 : ℝ≥0∞)^256)⁻¹
```

If Bob can choose $a_i$ or $t$ after seeing the draw, we need a
separate argument. A cached challenge also gives no new randomness.

## What if Bob already asked for those bytes?

The [byte game](../../../lean-vcv/MuSigRaw.lean) gives Alice, Bob
and the final verifier the same cached answer at a given input.
The challenge address commits to the output length 32 and the
packed encodings $C(R)$ and $C(Q)$, each 66 bytes, followed by the
message. Changing the length *in the address* changes the input.
Asking to inspect more of the output at the same address doesn't.

We split each bounded oracle response as follows.

```text
|     32 bytes     |     34 bytes     | optional tail |
|<-- challenge --->|
|<------ 66-byte nonce draw --------->|
```

The two labels refer to distinct addresses. At a nonce address
the signer uses the first 66 bytes. At a challenge address the
verifier uses the first 32. Either way Bob can read the rest.

The [shared cell](../../../lean-vcv/ChallengePrefix.lean) keeps the first
66 bytes together. Its bijection splits those bytes into a challenge and
suffix without losing information.

```lean
def splitCell : E × Suffix ≃ ChallengeDraw := finProdFinEquiv

def first32 (u : ChallengeDraw) : E := (splitCell.symm u).1
```

Here $E$ is [`Fin (2^256)`](../../../lean-vcv/ShortChallenge.lean).
Sampling a uniform element of $E$ and an independent suffix gives
exactly the same distribution as sampling the whole response at
once. [`byte_gap`](../../../lean-vcv/MuSigRawFork.lean) therefore
proves an equality for the success probabilities. Draft 4 charged
a statistical distance to replace a reduced 66-byte challenge with
a uniform scalar. We don't make that replacement here.

## What does replay prove?

The peer submits a roster, a message and a signature. The game
checks membership, freshness under the chosen [scope](../../../lean-vcv/MuSigForgery.lean),
and the final signature. Let $\epsilon$ be the probability of
acceptance and $q$ the budget for challenge reads before the final
verification. The peer and signer both contribute to $q$.

[`raw_live_bound`](../../../lean-vcv/MuSigRawLive.lean) gives

$$
\Pr[\text{successful replay with both histories}]
\;\ge\;
\epsilon\max\left(0,\frac{\epsilon}{q+1}-2^{-256}\right).
$$

The extra read covers final verification. A fresh uniform challenge
can repeat the first answer with probability $2^{-256}$. On a
successful replay both transcripts agree on $(R,Q,m)$ and have
different challenges. The [fork theorem](../../../lean-vcv/MuSigFork.lean)
identifies a scalar for $Q$ and records the two verification equations.
The rosters can differ. The signer in this game has its actual
secret key. This bound alone doesn't give 256 bits of concrete
security.

## What carries over from PR #15?

[PR #15](https://github.com/Roasbeef/libp521/pull/15) added a separate
[reservation game](../../../lean-vcv/MuSigReservations.lean). Alice can
publish before Bob selects a roster and tweaks. The short-challenge
version keeps the same one-use checks. The replay bound uses the same
$2^{-256}$ term as above and drops the cost of replacing a reduced
challenge with a uniform scalar.

In the [algebraic group model](musig2-security.md), fix the possible
targets before the first challenge read. Each target can match at most
one 32-byte value. The [staged bound](../../../lean-vcv/MuSigAGMChallenge.lean)
charges at most $(q\ell+1)2^{-256}$ for $q$ slots, $\ell$ table entries
and one extra target. The [binding coefficient](../../../lean-vcv/MuSigBindingCollision.lean)
still uses a 66-byte draw. Its bound is unchanged.

The [online reduction](musig2-security.md#what-does-the-online-bound-leave-open)
still needs to account for adaptive query order, including signer-internal
reads, and for histories where a forgery adds no independent equation.
The short challenge changes the costs for covered histories. It does
not settle those remaining cases.

## Replay in Lean

From `lean-vcv/`, run `lake build MuSigRawLive`. To see the result
types and check their axioms, save this block as a Lean file and
run `lake env lean` on it.

```lean
import MuSigRawLive

open P521.Spec.Security.MuSig
open Live.RawChallenge

#check AggregateFork.weighted_hit
#check byte_gap
#check raw_live_bound
#check raw_averaged_bound
#print axioms AggregateFork.weighted_hit
#print axioms byte_gap
#print axioms raw_averaged_bound
```
