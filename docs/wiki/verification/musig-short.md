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

```lean
abbrev Rest (tail : Nat) := Fin (256^34) × Fin (256^tail)
abbrev Raw (tail : Nat) := E × Rest tail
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

## What carries over to PR #15?

[PR #15](https://github.com/Roasbeef/libp521/pull/15) studies
a stronger game for draft 4. In this branch's shared mode the
signer obtains nonces and challenges from the peer's byte table.
Roster construction and nonce binding still use a fixed profile.
The peer starts a signing session with a roster. The proof of
[`early_route`](../../../lean-vcv/MuSigRawLive.lean) separates
the pre-roster nonce labels from the challenge domain. It doesn't
model a complete pre-roster reservation or a tweaked signing session.

In the [algebraic group argument on #15](https://github.com/Roasbeef/libp521/blob/codex/proof-gaps/lean-vcv/MuSigAGMChallenge.lean),
the challenge step bounds the chance of hitting one of a set of
exceptional values. The draft 4 proof uses $129/256^{66}$ per target.
For a fresh short challenge and $N$ targets fixed before it, a union
bound gives at most $N/2^{256}$. We can specialize `weighted_hit`
to $a=1$ for a single unweighted target. The
[collision calculation for the binding coefficient](https://github.com/Roasbeef/libp521/blob/codex/proof-gaps/lean-vcv/MuSigBindingCollision.lean)
still concerns a 66-byte draw.

To apply this argument to Bob's adaptive choices we still need to
establish which targets and coefficients were fixed before each first
read, including reads preceding a signing session. Then we need to
connect that record to the individual signer's security game. The
aggregate replay theorem doesn't establish either step.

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
