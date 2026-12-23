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

## How does the byte verifier fit into the game?

Suppose Bob hands us 131 bytes. The game wants a commitment $R$ and a
scalar $s$. Before we can use a theorem about those two values, we need
to show what happens for **every** string Bob can hand us.

The first byte is a good example. Suppose it's `0x1e`. The
[decoder](../../../lean/WaystoneSignature.lean) recovers the point
header `0x0a` and the top bit of $s$, which is 1. When we hash $R$,
we use `0x0a`. Hashing `0x1e` instead would let the response change
the challenge input. The point still has to exist and $s$ must be
less than $n$. A response of zero passes the range check.

The [executable verifier](../../../lean/WaystoneVerify.lean) takes a
callback for the challenge. We can plug in the actual tagged SHA256
computation or ask VCVio for a 256-bit answer. Both use the same
parser and the same [group check](../../../lean/WaystoneEquation.lean).

```lean
import Security
open P521.Waystone
#print verifyM
#print Accepts
#check verify_correct
#check verify_reconstructed
```

The theorem goes both ways. The key and signature must encode finite
points $Q$ and $R$ and a canonical scalar $s$. For those bytes, these
two checks accept exactly the same inputs.

```math
sG = R + eQ
\quad\Longleftrightarrow\quad
R = sG - eQ.
```

The second check lets an implementation reconstruct the point and
compare its x coordinate and y parity. It must reject the identity.
The [Lean and Rocq walkthrough](../../../lean-rocq/README.md)
follows this check into the VST contracts for Waystone's C parser and
verifier. The [exported predicate](../../../lean/WaystoneConcrete.lean)
fixes every operation, including the SHA256 rounds, affine formulas
and list lookups. Rocq checks that the imported predicate agrees
with [parsing and verifying](../../../lean-rocq/ConcreteBytes.v)
on the original byte lists. The current Goose proofs cover the
earlier Go profile.

### Where does the randomness enter?

Take the same parsed signature and consider the two calls to
[the typed verifier](../../../lean-vcv/WaystoneVerifier.lean).

* In `concrete_eq`, $e$ is the big-endian integer from the 32-byte
  digest of the tagged payload. We prove it fits in 256 bits.
* In `check_eq`, $e$ comes from the game's shared oracle at
  $((Q,m),R)$. If Bob has already asked that question, the verifier
  gets the same answer. A failed parse makes no query.

The payload is $C(R)\parallel C(Q)\parallel m$. Each point takes
exactly 66 bytes, so two different finite triples can't give the same
payload. This says nothing about collisions in the digest itself.

```lean
import Security
open P521.Waystone
#check payload_injective
#check check_cases
#check check_eq
#check concrete_eq
#check Refinement.parse_iff
#check Refinement.verify_iff_imported
#check Refinement.verify_lists
#check Refinement.verify_concrete
#check accepts_iff_typed
#check decision_iff_typed
#check concrete_iff_typed
```

### Does this change the bound?

We leave Alice, Bob and the signing log alone. After Bob submits his
typed answer, `wireTrial` encodes the final key and signature and runs
the byte verifier. `wire_trial_eq` proves equality of the two oracle
programs before we sample any replies. Running either one against the
same initial cache therefore gives the same distribution of results
and final caches. The probability of a win is unchanged.

```lean
import Security
open P521.Waystone P521.Spec.Tweaked
#print wireTrial
#check wire_trial_eq
#check wire_advantage_eq
#print axioms wire_advantage_eq
```

So we can substitute `wireAdvantage` for `keyAdvantage` in
`nonzero_euf_cma` without another error term. The adversary in this
theorem still submits typed values. Separately, `check_cases` covers
arbitrary byte submissions. A full byte game would also have to model
the caller's raw hash queries and the signing replies it saw along
the way.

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
The final check can use the Waystone encoding. The theorem leaves
concrete hash security, deterministic nonce derivation, signing replies
on the wire and a running-time analysis open.
Independent users and MuSig2 cosigners can supply keys whose offsets
from $P$ are unknown. Those settings need separate arguments.
