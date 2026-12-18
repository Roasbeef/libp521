---
title: Does Schnorr need a full-width challenge on P-521?
type: walkthrough
updated: 2026-12-17
sources: [lean-vcv/ShortChallenge.lean, lean-vcv/SchnorrEnd.lean, lean-vcv/MuSigRawLive.lean]
---

# Does Schnorr need a full-width challenge on P-521?

**The single-signer reduction still works with a 256-bit challenge.**
The proof needs two different challenges to stay different modulo
$n$. Every 256-bit integer fits below the P-521 group order, so we
get that for free. What changes is the probability of seeing the
same challenge twice when we rerun the experiment.

| What are we trying to predict? | Draft 4, ideal scalar game | Draft 5, ideal short challenge game |
|---|---:|---:|
| One particular simulated nonce point $R$ | $1/n$ | $1/n$ |
| The previous challenge on a fresh draw | $1/n$ | $1/2^{256}$ |

The first row concerns how we answer signing requests. The second
concerns what we do with a successful forgery. Neither row gives the
probability of forging a signature.

## What game are we playing?

I give you a public key $P=dG$. You can ask me to sign messages of
your choice, read the hash oracle and choose what to ask next based
on any of my replies. You win if you give me a valid signature on a
message you never asked me to sign. This is the single-signer
unforgeability game under chosen-message attack (EUF-CMA).

In [draft 5](../specs/packed.md), a signature consists of a packed
point $R$ and a scalar $s$. I'll write $H(R,P,m)$ for the framed
32-byte challenge hash, interpreted as an unsigned big-endian integer.
Verification checks

$$
sG=R+eP,\qquad e=H(R,P,m).
$$

In the model, we keep a table of hash inputs and answers. A new input
gets a random answer. Reading it again gives the same bytes. The
question for the proof is whether we can turn someone who wins this
game into an algorithm that recovers $d$ given only $P$.

## Guessing the challenge

Suppose you pick a message, guess a value $e_0$, pick a response $s$
and work backwards to get $R=sG-e_0P$. Assume $R$ is finite and the
input $(R,P,m)$ is fresh. What's the chance the hash agrees with
your guess?

$$
\Pr[H(R,P,m)=e_0]=2^{-256}.
$$

That's one guess at one fresh input. For $q$ such guesses the union
bound gives at most $q/2^{256}$. Asking the same question twice
doesn't buy another guess. This calculation covers that particular
strategy. The reduction below has to handle an arbitrary player.

## Guessing the commitment

Now switch sides. How can I answer your signing requests if I'm
given $P$ and don't know $d$?

In the [simulator](../../../lean-vcv/ShortChallenge.lean#L49), I
pick a random 256-bit $e$ and a uniform scalar $s$, then work
backwards in exactly the same way. The difference is that I control
the simulated oracle. If the slot is empty, I can record $e$ as
the answer for $(R,P,m)$ and return $(R,s)$.

What if you already asked about that point? I can't overwrite an
answer you saw. To bound how often that can happen, fix any point
$R_0$ you picked before this draw. **Even if I tell you $e$**, there's
exactly one $s$ modulo $n$ that satisfies $sG=R_0+eP$. So

$$
\Pr[sG-eP=R_0\mid e]=\frac{1}{n}.
$$

Try setting $e=0$. Then $R=sG$ is uniform over all $n$ points.
Setting $e=1$ shifts every point by $-P$. Each point still occurs
exactly once as $s$ runs through the scalars. In Lean,
[`predictability`](../../../lean-vcv/ShortChallenge.lean#L69)
uses this equality to bound the probability of any particular encoded
commitment by $1/n$. The intermediate game includes the identity.
The wire signer rejects a zero nonce and reduces a 66-byte draw.
We account for those details when we connect the games.

## Why replay a forgery?

Suppose you win. We run you again with the same random choices and
the same answers up to the first query for the winning $(R,P,m)$.
If you never asked for that challenge, the verifier's final read
can be the first query. At that point in the replay we supply a fresh
answer $e'$. Within either run, repeated reads still agree.

You might now take a different path or fail to produce a valid
signature. But if both runs succeed at the same input, we have

$$
sG=R+eP,\qquad s'G=R+e'P.
$$

Subtract the equations. The nonce point cancels and we're left with

$$
(s-s')G=(e-e')P,\qquad d=(s-s')(e-e')^{-1}\pmod n.
$$

That last step needs $e\ne e'$ modulo $n$. Since $2^{256}<n$,
the [embedding is injective](../../../lean-vcv/ShortChallenge.lean#L125).
The only way the fresh draw can repeat the original challenge is to
draw the same 32 bytes. That's where the $2^{-256}$ term enters
the replay proof. The [special soundness lemma](../../../lean-vcv/ShortChallenge.lean#L44)
handles the algebra once we have two accepting transcripts.

## What does Lean actually bound?

Let $q_S$ count the allowed signing requests and $q_H$ the allowed
public oracle reads. Write $h=q_H+q_S+1$ for the hash budget passed
to the typed reduction. With $\epsilon$ the adjusted success
probability defined below, [`wire_euf_cma`](../../../lean-vcv/SchnorrEnd.lean#L110)
gives the following lower bound on the reduction's success.

$$
\Pr[\text{recover }d]\ \ge\
\epsilon\max\left(0,\frac{\epsilon}{h+1}-2^{-256}\right).
$$

The denominator accounts for having to replay at the right query.
The subtraction accounts for getting the same challenge back.
If the right-hand side is zero, the bound gives us no information.
In particular, this isn't a claim of 256 bits of concrete security.

<details>
<summary>How do we get from the wire game to the adjusted probability?</summary>

Let $p$ be the probability of a fresh-message forgery in the byte
game. Write $[x]_+=\max(0,x)$. The [adjustment](../../../lean-vcv/SchnorrEnd.lean#L106)
in the theorem is

$\displaystyle \epsilon = \left[ \frac{n-1}{n}\left[p-(q_H+2q_S+1)\delta\right] _ {+} -\frac{q_S(q_S+h)}{n} \right] _ {+}.$

* The wire game samples a nonzero key. The typed game samples from
  all $n$ scalars, giving the factor $(n-1)/n$.
* The [66-byte nonce draw](vcvio.md#where-the-wide-reduction-costs-probability)
  has distance $\delta=r(n-r)/(nM)$ from uniform for $M=2^{528}$
  and $r=M\bmod n$. The bound conservatively charges that rate for
  every selected read. The 32-byte challenge itself has no reduction
  bias. [Splitting the oracle response](../../../lean-vcv/ChallengePrefix.lean)
  keeps the suffix available if a caller later requests more bytes.
* The last term adds up the commitment prediction cost over signing
  requests and potentially occupied slots. This is where the first
  row of the table enters the bound.

</details>

## What about MuSig2?

The same subtraction recovers a scalar for the aggregate key $Q$.
Suppose $Q=a_AP_A+a_BP_B$. Recovering $a_Ad_A+a_Bd_B$ still leaves
us with Bob's contribution. We can't assume a malicious Bob tells
us $d_B$ just because he supplied $P_B$.

The [live replay theorem](../../../lean-vcv/MuSigRawLive.lean#L300)
keeps both histories and extracts an aggregate witness. The signer
in this game still knows its secret. The [MuSig2 walkthrough](musig-short.md)
explains which choices Bob can make, why their timing matters and
what remains open for malicious cosigners.

## Check the result

From `lean-vcv/` run `lake build SchnorrEnd MuSigRawLive`. The
following checks give the types of the individual steps in Lean.

```lean
import SchnorrEnd
import MuSigRawLive

#check P521.Short.predictability
#check P521.Short.sound
#check P521.Spec.SchnorrCurve.Short256.inj
#check P521.Spec.SchnorrAdapter.wire_euf_cma
#check P521.Spec.Security.MuSig.Live.RawChallenge.raw_live_bound
#print axioms P521.Spec.SchnorrAdapter.wire_euf_cma
```
