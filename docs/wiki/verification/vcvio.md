---
title: Reading the VCVio security proofs
type: walkthrough
updated: 2026-12-12
sources: [lean-vcv/Security.lean, lean-vcv/lake-manifest.json]
---

# Reading the VCVio security proofs

Suppose the Schnorr signer reads 98 bytes from the XOF at address
$a$. A caller then asks for the first 32 bytes at exactly $a$. What
should the caller get? The first 32 bytes the signer saw. If our proof
hands out 32 new bytes, we've changed what a caller can learn.

This is a useful first example because all three P-521 drafts change
how we get bytes from a hash. Here's what we want to know in each case.

| Draft | What changed | What the proof measures |
| --- | --- | --- |
| [Schnorr](../specs/schnorr.md) | Wide draws, x-only points and a masked secret in the nonce input | Forging a signature on a new message, including the cost of changing the draw distribution |
| [HD derivation](../specs/hd.md) | A 98-byte tweak input followed by a 64-byte chain code | Distinguishing one exposed hardened child from an independently generated one |
| [MuSig2](../specs/musig2.md) | Two wide nonce draws, with or without a message at nonce creation | Reusing a consumed handle and hitting an earlier nonce address |

The [Go inventory](coverage.md) asks whether the implementation computes
the specified result. Here we ask how well an adversary can do when
it chooses its next request after seeing earlier replies. We use
[VCVio](https://github.com/Verified-zkEVM/VCVio/tree/a67dc14a18c8fb0327b8d23d7207652d5f318c29)
to write those experiments as Lean programs and compare their probabilities.

## Run a two-query experiment

Open [`same_address_prefix`](../../../lean-vcv/SchnorrPrefixNonce.lean).
The body of `prog` makes two requests.

```lean
let privateAnswer ← askPrefix true a 98
let publicAnswer ← askPrefix false a width
return (privateAnswer, publicAnswer)
```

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

The wire adversary can request at most $98+\mathit{tail}$ bytes.
A raw prefix read at an existing address differs from changing a
length field **inside** the [framed address](../../../lean/SecurityTranscript.lean).
The latter can select a different table entry.

## Follow one Schnorr signing request

Read [`signLogged`](../../../lean-vcv/SchnorrWireLog.lean) alongside
[`signBody`](../../../lean-vcv/SchnorrWireGame.lean). Both read an
auxiliary mask, the private nonce block and a challenge. The logged
version retains the actual mask. `signLogged_erase` proves that
discarding its receipt gives the same program result.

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
found a scalar for $\operatorname{normal}(dG)$. We only need overlap
to imply $W$. A run satisfying both $F$ and $W$ counts once.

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
after signing and handle witness recovery. These count different
operations from the wide-draw bound above.

## Follow a hardened HD exposure

In [P521-HD](../specs/hd.md), expanding the child transcript gives us
162 bytes. Interpret the first 98 as the big-endian integer $x$. The
remaining 64 bytes become the chain code. A private parent scalar $d$
gives the child scalar $z=(d+x)\bmod n$. If $z=0$ the caller sees
rejection. A proof that discards these runs would change the experiment.

In [`wideExperiment`](../../../lean-vcv/HardenedWide.lean), the
adversary gets the parent xpub, can read XOF prefixes, selects a
hardened index, sees the full private child or rejection, and can
read more prefixes. If it already queried the target address, the
experiment keeps the answer it saw. Otherwise the experiment uses
the fresh block and the supplied stream tail for subsequent reads.

The simulator knows the parent xpub. How can it hand out a child
without knowing $d$? Write $M=nQ+r$. In the first $nQ$ inputs,
every child scalar occurs exactly $Q$ times. Choose $z$ uniformly,
including zero, and choose $0\le j<Q$ independently. The proof uses

$$
x=nj+((z-d)\bmod n)
$$

to match these draws to the real experiment. Only the proof uses
$d$ to write this correspondence. The simulator hands out $z$ and the
independent chain code, or reports rejection. If the two executions
disagree, the [query log](../../../lean/HardenedAdaptive.lean) contains
a candidate for $d$ that the simulator can check against the public key.

[`hardened_162`](../../../lean-vcv/HardenedWide.lean) combines that
argument with the incomplete final block. For the adversary's output bit,

$$
\left|\Pr[B_{\rm real}]-\Pr[B_{\rm sim}]\right|
\leq \frac{r}{M}+\Pr[\text{simulator recovers the parent scalar}],
\qquad \frac{r}{M}<2^{-264}.
$$

Only the first term has the numerical bound. The experiment samples
the fresh prefix and chain code independently. Its setup supplies the
other table entries, the adversary and the tail. Interpreting those
entries as a random XOF requires the corresponding consistent stream law.

The [multiple-exposure game](../../../lean-vcv/HardenedMulti.lean)
allows up to $k$ distinct hardened indices under one parent, interleaved
with raw queries. Requesting the same child again returns the cached
answer, including rejection. A new index beyond the budget terminates
the game with `false`. The proof charges $k r/M$ for the whole random
tape, even if some entries go unused, plus one probability of recovering
a matching scalar from the full simulated transcript. The setup supplies
a table and per-index tails. A random-XOF interpretation also needs
consistent sampling and enough tail bytes for the queries. Descending
to a new parent would require a different experiment.

Try changing the index to a normal one. The parent xpub now suffices
to compute the tweak. Given the child scalar, subtracting that tweak
recovers the parent scalar. [`normal_recover_parent`](../../../lean/HardenedExtraction.lean)
proves this different outcome.

## Follow a MuSig2 session

Consider a Lightning peer that needs to send a public nonce before it
knows the message. The [nonce transcript](../../../lean/MuSigNonceROM.lean)
uses `musig/pre/nonce1` and `musig/pre/nonce2`. If the message is
already fixed, it uses `musig/nonce1` and `musig/nonce2` and includes
the message. Both slots use the same 32-byte seed. Distinct labels
give them distinct addresses.

The [interactive game](../../../lean-vcv/MuSigInteractive.lean)
lets a strategy choose each command from the replies so far.

| Command | What the caller learns | What happens to state |
| --- | --- | --- |
| `begin` | A handle and public pair, or rejection | A successful call appends a live handle. |
| `probe` | The 98-byte response at a framed nonce address | A repeat reads the cached answer. |
| `finish` | A partial signature or rejection | An existing handle is consumed, even on a wrong message or local pair. |

Try `begin` with a fixed message, then `finish` with a different message,
then retry with the original one. The mismatch consumes the handle.
[`play_preserves_spent`](../../../lean-vcv/MuSigInteractive.lean)
shows that later commands can't make a spent handle live again.

There are two different comparisons. `play_eq_replacement` checks
exact equality when the replacement samples only on cache misses.
[`adaptive_transcript`](../../../lean-vcv/MuSigAdaptiveBound.lean)
asks what changes if a valid Begin always draws two new blocks and
writes both to the cache. For any event $E$ on the public replies,

$$
\left|\Pr_{\rm cached}[E]-\Pr_{\rm fresh}[E]\right|
\leq \sum_{i=0}^{s-1}\frac{q_0+2i}{2^{256}}.
$$

Here $s$ counts commands, including probes and finishes. The initial
list of $q_0$ addresses must cover the cache. Each command adds at
most two addresses. The strategy fixes its request before the game
samples a fresh independent seed. Each earlier address can match at
most one seed across the two labels when the fields fit their framing.
That's why the numerator doesn't have another factor of two.

For three commands and an empty cache the bound is $(0+2+4)/2^{256}$.
It can overcount. A Finish doesn't generate a pair. Probes after a
Begin can still read both stored blocks in either game. The bound
concerns prior-address hits and doesn't say a malicious co-signer
can't forge an aggregate signature.

### What if the same pair signs more than once?

[`ShareRow.equation`](../../../lean-vcv/MuSigShare.lean) starts with
an accepted `checkShare` at a specified slot. For signer point $P$
and public nonce pair $(U,V)$, undoing the aggregate nonce sign gives

$$
y_i G=U+b_i V+c_i P.
$$

Here $b_i$ is the nonce binding coefficient. Apply the nonce sign to
**both** the response $y_i$ and the weighted challenge $c_i$ when
forming the row. The roster weight already includes the aggregate
key sign. Subtract two rows with the same $b_i$ and different $c_i$
and both nonce points cancel. For three rows, the proof instead
requires a nonzero determinant of the rows $(1,b_i,c_i)$.

`ShareFork.success_le_dlog` converts a public-key-only algorithm
producing such a triple into a discrete-log solver. The supplied rows
must pass the share checks. The theorem doesn't show how to obtain
three rows, supply a signing oracle, or check how the supplied rosters
and rounds were constructed.

## Replay and check the boundary

From the repository root run

```sh
cd lean-vcv
lake build Security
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
