# Signing with a public additive tweak

Suppose Alice tells Bob her public key $P=dG$. He asks her to sign
the same transaction twice, first with $P$, then with $P+7G$. What
about a third signature under $P+8G$?

The [VCVio game](../../../lean-vcv/TweakedSchnorr.lean) counts that
third signature as a win if it verifies. Bob has seen the transaction,
but he hasn't asked for a signature on it under that key. The game
checks freshness of the **final key and message together**. A different
signature for an already requested pair doesn't count.

## What can Bob choose?

Bob knows $P$ and can interleave public hash queries and signing
requests. Each request includes a scalar $t$ and message $m$. He can
pick both after seeing any earlier replies. He can also hash arbitrary
public points. Only signing requests and the final submission must
supply the tweak relating the key to $P$.

```lean
import Security
open P521.Spec.Tweaked
#print Request
#print World
#print trial
#check address_injective
```

The request type requires $Q=P+tG$ to be finite. With one base key,
two tweaks give the same public key exactly when they are equal modulo
$n$. A list of additive tweaks contributes its sum. This game doesn't
model a wallet's intermediate rejection rules for a list.

The signer draws a fresh scalar $k$ independently per request and uses
one shared random oracle indexed by $((Q,m),R)$. This tuple identifies
the three logical inputs. The [draft](../specs/waystone.md#which-bytes-does-the-signer-hash)
serializes them in the order $R,Q,m$.

```math
R=kG,\qquad e=H(R,Q,m),\qquad s=k+e(d+t)\pmod n.
```

The typed game uses a separate symbol for an identity commitment.
On that draw the signer reads the challenge and returns a failure
without exposing $s$. Every signing request enters the log, even a
failure. A submission must contain a finite $R$. Hash queries alone
never enter the signing log.

## How can the proof answer Alice's signing requests?

The ordinary [Schnorr theorem](schnorr-short.md) works with any message
type. Give it the pair $(Q,m)$ as its message. Its signer knows only
the original secret $d$. It produces $(R,z)$ with $z=k+ed$. The wrapper
asks for the challenge at the same address and returns $s=z+et$.

```math
(z+et)G=R+eP+etG=R+eQ.
```

The public tweak suffices in both directions. For Bob's final signature
the wrapper submits $(R,s-et)$ to the original verifier. Keeping $Q$ in
the signed message ensures that the verifier looks up the same challenge.

```lean
import Security
open P521.Spec.Tweaked
#print adapt
#check reread
#check same_sign
#check responses
#check verify_shift
#check trial_eq
```

Open `reread` and consider the two cases. A cache hit returns the
existing challenge twice. A cache miss samples one challenge and
installs it before the next read. In both cases the extra lookup
leaves the same final cache. Then `responses` inducts over the caller's
program. It preserves the replies, the signing log and the hash cache.
This is why Bob can choose his next tweak after seeing Alice's reply.

## What does the bound say?

Write $p$ for the probability of a fresh valid submission when $d$
is sampled uniformly from the nonzero scalars. Let $q_S$ and $q_H$
bound Bob's signing requests and hash queries on every path. These
bounds must hold for every public input, including the identity in
the underlying game. The wrapper makes one additional public read for
each signing request and one for the final submission. A repeated read counts against the
query budget even when it costs no new random draw.

```math
h=q_H+q_S+1,\qquad
\epsilon=\max\left(0,\frac{n-1}{n}p-\frac{q_S(q_S+h)}{n}\right).
```

```math
\epsilon\max\left(0,\frac{\epsilon}{h+1}-2^{-256}\right)
\leq \Pr[\text{the reduction succeeds in the discrete-log game}].
```

```lean
import Security
open P521.Spec.Tweaked
#check budget
#check advantage_eq
#check nonzero_euf_cma
#print axioms nonzero_euf_cma
```

The factor $(n-1)/n$ accounts for the extra zero key in the underlying
typed theorem. The signing commitment still ranges over the full group.
Only the challenge repeat term uses $2^{-256}$.

This is a bounded single-user EUF-CMA reduction in an ideal model.
It leaves the concrete tagged hashes, deterministic nonce derivation,
exact byte encodings and a running-time analysis outside the theorem.
Independent users and MuSig2 cosigners can supply keys whose offsets
from $P$ are unknown. Those settings need separate arguments.
