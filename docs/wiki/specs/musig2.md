# Two-round MuSig2 over P-521, draft 2

| Proposal | P521-MuSig2 |
|---|---|
| Status | Experimental local draft, unnumbered |
| Type | Specification |
| Version | 2 |
| Required profile | [libp521/v2 with SHAKE256](expansion.md) |

## Abstract

This experimental subset of [BIP 327](https://bips.dev/327/) uses
[the shared encodings](expansion.md) and produces an ordinary
[Schnorr signature](schnorr.md). It requires distinct keys, fixes the
roster before round one, omits key tweaks and aborts on aggregate
infinity. These restrictions and transcript changes need independent
review. We make no claim that the BIP 327 security argument carries over.

## Motivation

A set of signers wants a single signature accepted by the same P-521
verifier as an individual signature. We agree on an ordered roster
before generating nonces. We can exchange nonce pairs before we know
the message. [BIP 327 calls this preprocessing](https://bips.dev/327/#nonce-generation).

For example, two Lightning peers can exchange public nonces for their
next commitment while the transaction is still undecided. Once both
peers have checked the update and computed its signing digest, they
can send partial signatures without another nonce exchange. Each
signing attempt needs its own pair, including separate attempts for
different commitment transactions. This draft still requires the
signer roster up front.

## General signing flow

Alice and Bob agree on the ordered public keys. In round one each
sends one public nonce pair. They must agree on the message before
computing `GetSessionValues`. In the second round each sends
one partial signature. Anyone with both sets of messages can check the
partials and produce a signature for the aggregate key.

| Step | Algorithm | Lean |
|---|---|---|
| Set up the keys | [`IndividualPubkey` and optional `KeySort`](#individualpubkey-and-keysort) | `compressed`, `ordered` |
| Agree on the signing key | [`KeyAgg` (AggregateKeys)](#keyagg) | `roster` |
| Round 1, send a nonce pair | [`NonceGen`](#noncegen) | `start` |
| Collect nonce pairs | [`NonceAgg`](#nonceagg) and [`GetSessionValues`](#getsessionvalues) | `prepare` |
| Round 2, send a partial signature | [`Sign`](#sign) | `attempt`, `share` |
| Check each partial signature | [`PartialSigVerify`](#partialsigverify) | `checkShare` |
| Combine and verify | [`PartialSigAgg`](#partialsigagg) | `combine` |

These are [BIP 327](https://bips.dev/327/#specification) algorithm
names. The arguments below reflect this profile. In particular, keep
the individual nonce pairs after aggregation. Each signer needs its
own pair to check its position and every verifier needs the pairs to
check the partial signatures.

## Specification

Each algorithm gives the byte or group operations first, then the Lean
definition. The excerpts share [Spec.lean](../../../lean/Spec.lean) and
[Drafts.lean](../../../lean/Drafts.lean) in namespace `P521.Spec`.
Read `none` as failure. Use `shake` for the profile. The code uses
`be width value` for fixed-width integers, `num` for decoding, `base k`
for $kG$, `times k P` for $kP$ and `plus` for point sums. All points
passed to these last two operations are affine or infinity. Run
`lean/check.sh` to replay the examples. The [proofs](#proofs) are
collapsed at the end.

### Curve and byte strings

Use secp521r1 from [SEC 2 §2.6.1](https://www.secg.org/sec2-v2.pdf),
with cofactor one. Write O for infinity and G for the generator. Points
satisfy y² = x³ − 3x + b modulo p = 2⁵²¹ − 1. Scalar operations use the
prime order n. Concatenate the hex lines for each constant.

    n =
        01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
        fa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
    b =
        0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109
        e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
    x(G) =
        00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3d
        baa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66
    y(G) =
        011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e66
        2c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650

All integers use unsigned big-endian encoding. U32 and U64 occupy four
and eight bytes respectively. INT reads a byte string as an integer.
S(d) encodes 0 ≤ d < n in 66 bytes, including leading zeros. A secret
must also be nonzero. X(P) encodes a finite point's x coordinate in 66
bytes. C(P) prefixes X(P) with hex 02 for even y and 03 for odd y.

To lift $x$ with parity $j \in \{0,1\}$, require $x<p$. Compute
$u$, $r$ and $y$ below, then check $y^2\bmod p=u$ and $y\bmod 2=j$.
Reject an impossible parity, any unknown prefix or wrong input length.
Reject infinity wherever a point encoding is required. Never reduce a
received encoding to make it fit.

$$
\begin{aligned}
u&=(x^3-3x+b)\bmod p, & r&=u^{2^{519}}\bmod p,\\
y&=\begin{cases}r&r\bmod 2=j\\-r\bmod p&\text{otherwise}\end{cases}
\end{aligned}
$$

```lean
def liftX (raw : Bytes) (parity : Nat) : Option J := do
  let x := num raw
  guard (raw.size = 66 ∧ x < p)
  let u := sub (x^3 + coeffB) (3*x)
  let r := (List.range 519).foldl (fun y _ => y*y%p) u
  let y := if r%2 = parity then r else sub 0 r
  guard (y*y%p = u ∧ y%2 = parity)
  return ⟨x,y,1⟩

def unpack (raw : Bytes) : Option J := do
  guard (raw.size = 67)
  let tag := raw[0]!.toNat
  guard (tag = 2 ∨ tag = 3)
  liftX (raw.extract 1 67) (tag%2)
```

### Expanding the hash output

Use [SHAKE256](https://csrc.nist.gov/pubs/fips/202/final) as an
extendable-output function. All lengths below count bytes. Quoted text
is ASCII without a terminator. The operator || concatenates bytes. Frame
each field separately, even an empty field. Reject lengths that do not
fit U64.

$$
\begin{aligned}
F(x)&=\mathrm{U64}(|x|)\parallel x,\\
T&=F(\text{libp521/v2})\parallel F(\text{SHAKE256})\parallel F(t)\\
 &\quad\parallel\mathrm{U64}(L)\parallel F(x_1)\parallel\cdots\parallel F(x_m),\\
D(L,t,\mathbf{x})&=\mathrm{SHAKE256}(T,8L).
\end{aligned}
$$

```lean
def frame (a : Bytes) := be 8 a.size ++ a

def derive (s : Profile) (size : Nat) (label : String) (parts : List Bytes) : Bytes :=
  let header := frame (text "libp521/v2") ++ frame (text s.id) ++ frame (text label) ++ be 8 size
  s.expand (parts.foldl (fun acc a => acc ++ frame a) header) size
```

Absorb T once and squeeze exactly L bytes. The length is also in T,
so calling D twice for shorter outputs changes the transcript. A
single SHA512 digest only supplies 512 bits. We reduce all 528 bits of a
66-byte draw. Let $M=2^{528}$ and $r=M\bmod n=128(2^{521}-n)$.
Each residue below $r$ has 129 preimages. Each other residue has 128.
For a uniform draw the [statistical distance](expansion.md#why-66-bytes)
from a uniform scalar is $r(n-r)/(nM)<2^{-262}$. Expansion preserves
the entropy limit of the seed.

For scalar hashes, reduce only locally expanded bytes. The profile is fixed
for every step of the protocol.

$$
H(t,\mathbf{x})=\mathrm{INT}(D(66,t,\mathbf{x}))\bmod n.
$$

```lean
def hash (s : Profile) (label : String) (parts : List Bytes) :=
  num (derive s 66 label parts) % n
```

### IndividualPubkey and KeySort

**`IndividualPubkey(sk)` → 67-byte public key.** Parse the 66-byte
secret as $d_i$ and require $1 \le d_i < n$. Compute $P_i=d_iG$ and
return $pk_i=C(P_i)$. In Lean this is `compressed dᵢ`. The parity byte
distinguishes two keys with the same x coordinate and opposite signs.

**`KeySort(pubkeys)` → ordered public keys.** Either agree on the
input order or compare all 67 bytes lexicographically as unsigned bytes.
Apply this choice once, before assigning positions. Use that order for
keys, nonce pairs and partial signatures. After duplicate rejection the
sorted keys satisfy

$$
C(P_1)<_{\mathrm{lex}}\cdots<_{\mathrm{lex}} C(P_{\ell}).
$$

```lean
def ordered (keys : List Bytes) (sort : Bool) :=
  if sort then keys.mergeSort (fun a b => decide (a.toList ≤ b.toList)) else keys
```

### KeyAgg

**`KeyAgg(pubkeys)` → `keyagg_ctx`.** This is the operation often
called `AggregateKeys`. The [Go context](../../../schnorr/musig2/context.go)
runs it during `NewContext`. Its result is reusable across messages.

1. Parse each compressed key. Require at least two keys and reject
   duplicates. Let $\ell$ be the number of keys. Positions start at
   one here and at zero in Lean and Go.
2. **`HashKeys(pubkeys)`** returns $L$ by hashing the concatenation
   as one framed input. **`GetSecondKey(pubkeys)`** selects $pk_2$.
   Because the keys are distinct, this is always the first key that
   differs from $pk_1$.
3. **`KeyAggCoeff(pubkeys, pkᵢ)`** gives the unadjusted coefficient
   $w_i$. Assign one to the second key. For every other key hash
   $L$ and $pk_i$ as two framed inputs. Sum the weighted points.

$$
\begin{aligned}
L&=D(64,\text{musig/list},C(P_1)\parallel\cdots\parallel C(P_{\ell})),\\
w_i&=\begin{cases}1&i=2\\H(\text{musig/weight},L,C(P_i))&i\ne2,\end{cases}\\
Q_0&=\sum_i w_iP_i.
\end{aligned}
$$

4. Reject any zero weight or infinite aggregate. For a finite point
   $A$, let $\epsilon(A)$ be $1$ for even $y(A)$ and $-1$ otherwise.
   Normalize the aggregate once and apply its sign to every coefficient.

$$
Q=\epsilon(Q_0)Q_0,\qquad a_i=\epsilon(Q_0)w_i\bmod n.
$$

```lean
structure Roster where
  keys : List Bytes
  weights : List Nat
  digest : Bytes
  pk : Bytes

def roster (s : Profile) (keys : List Bytes) : Option Roster := do
  guard (2 ≤ keys.length ∧ keys.eraseDups = keys)
  let points ← keys.mapM unpack
  let l := derive s 64 "musig/list" [keys.foldl (· ++ ·) #[]]
  let weights := keys.zipIdx.map fun (key,i) =>
    if i = 1 then 1 else hash s "musig/weight" [l,key]
  guard (!weights.contains 0)
  let q := plus (List.zipWith times weights points)
  guard (q.z ≠ 0)
  return ⟨keys,weights.map (signed · q.y),l,be 66 q.x⟩
```

Return the ordered keys, the adjusted coefficients $a_i$, the digest
$L$ and the 66-byte aggregate key $X(Q)$. Lean calls this context
`Roster`. **`GetXonlyPubkey(keyagg_ctx)`** reads its `pk` field.
Go's `CombinedKey` lifts those bytes to the even point $Q$.

**`GetSessionKeyAggCoeff(session_ctx, Pᵢ)`** finds the signer by
compressed key. Fail if the key is absent. BIP 327 returns the raw
coefficient $w_i$ here and accounts for aggregate parity in `Sign`.
This draft stores and returns the adjusted $a_i$ instead. For example,
if $Q_0$ has odd y, the second signer's coefficient becomes $n-1$.
Leave the individual keys unchanged and apply the sign only once.

### NonceGen

**`NonceGen(sk, i, keyagg_ctx, m, fresh)` → (secnonce, pubnonce).**
Check that `IndividualPubkey(sk)` matches the key at position $i$.
Supply the message $m$ if known. Otherwise pass $\bot$ to request
preprocessing. An absent message differs from a present empty string
and from a 32-byte all-zero digest. Each invocation requires 32 fresh
unpredictable bytes $f_i$. Never reuse this input with the same key.

For $j \in \{1,2\}$, let $F_i$ be the following list of inputs to frame individually.
The comma after $F_i$ appends a field to that list.

$$
\begin{aligned}
F_i &= (f_i,S(d_i),C(P_i),L,X(Q)),\\
k_{ij} &= \begin{cases}
H(\mathrm{tag}_j,F_i,m) & m\ne\bot,\\
H(\mathrm{pretag}_j,F_i) & m=\bot,
\end{cases}\\
R_{ij}&=k_{ij}G,\qquad N_i=C(R_{i1})\parallel C(R_{i2}).
\end{aligned}
$$

Use `musig/nonce1` and `musig/nonce2` for known messages. For
preprocessing use `musig/pre/nonce1` and `musig/pre/nonce2` and omit
the message field entirely. Each signer chooses locally. Both modes
produce the same wire format and require the same checks.

```lean
structure Secrets where
  first : Nat
  second : Nat
  pair : Bytes
  message : Option Bytes
  group : Roster
  position : Nat

def start (s : Profile) (g : Roster) (i d : Nat) (m : Option Bytes) (fresh : Bytes) :
    Option Secrets := do
  guard (0 < d ∧ d < n ∧ fresh.size = 32)
  let key ← g.keys[i]?
  guard (compressed d = key)
  let fields := [fresh,be 66 d,key,g.digest,g.pk]
  let nonce := fun j => match m with
    | some msg => hash s ("musig/nonce" ++ j) (fields ++ [msg])
    | none => hash s ("musig/pre/nonce" ++ j) fields
  let a := nonce "1"
  let b := nonce "2"
  guard (a ≠ 0 ∧ b ≠ 0)
  return ⟨a,b,compressed a ++ compressed b,m,g,i⟩
```

Abort if either scalar is zero. Keep the two scalars, position,
context, optional message
and local pair in the private `secnonce` state. Send only the 134-byte
`pubnonce` $N_i$. The Go caller supplies the randomness. A single-use
closure prevents a second call on the same state. It cannot prevent
recreating that state with repeated randomness.

### NonceAgg

**`NonceAgg(pubnonces)` → $(U,V)$.** Require exactly one 134-byte
pair per signer in key order. Reject duplicates. Decode each half
as a compressed point, then sum each column separately.

$$
U=\sum_i R_{i1},\qquad V=\sum_i R_{i2}.
$$

Reject either sum at infinity. Retain the ordered pairs alongside
the sums. The session context consists of the key aggregation context,
the agreed message and these public nonce data.

### GetSessionValues

**`GetSessionValues(session_ctx)` → $(b,T,h,R,e)$.** Compute the
binding coefficient $b$ and the effective nonce $T$. Reject infinity
before reading its parity. Use the even representative $R$ in the
Schnorr challenge. Lean's `prepare` performs both `NonceAgg` and this
step. Its `Round.nonce` holds $T$ so a signer can recover $h$.

$$
\begin{aligned}
b&=H(\text{musig/binding},C(U),C(V),X(Q),m), &T&=U+bV,\\
h&=\epsilon(T), &R&=hT,\\
e&=H(\text{schnorr/challenge},X(R),X(Q),m).
\end{aligned}
$$

```lean
structure Round where
  pairs : List (J × J)
  binding : Nat
  nonce : J
  challenge : Nat

def prepare (s : Profile) (g : Roster) (m : Bytes) (raw : List Bytes) :
    Option Round := do
  guard (raw.length = g.keys.length ∧ raw.eraseDups = raw)
  let pairs ← raw.mapM fun pair => do
    guard (pair.size = 134)
    return (← unpack (pair.extract 0 67), ← unpack (pair.extract 67 134))
  let u := plus (pairs.map Prod.fst)
  let v := plus (pairs.map Prod.snd)
  guard (u.z ≠ 0 ∧ v.z ≠ 0)
  let b := hash s "musig/binding" [pack u,pack v,g.pk,m]
  let t := plus [u,times b v]
  guard (t.z ≠ 0)
  let e := hash s "schnorr/challenge" [be 66 t.x,g.pk,m]
  return ⟨pairs,b,t,e⟩
```

### Sign

**`Sign(secnonce, sk, session_ctx)` → 66-byte partial signature.**
Consume the nonce state before checking any input, even on failure.
Use the key aggregation context saved by `NonceGen`. Reject any
conflicting context, even if the local key occupies the same slot.
Check the local public key and nonce pair against the saved state.
If `NonceGen` saved a message, reject a different one. Otherwise bind
the message now. In either case, use the actual message in both the
binding coefficient and the Schnorr challenge. Recompute the session values from the saved context,
the agreed message and the ordered nonce pairs.
Use $a_i$ from `KeyAgg` and $h$ from `GetSessionValues`. Return
$S(s_i)$ only if [`PartialSigVerify`](#partialsigverify) succeeds.

$$
s_i=\big(h(k_{i1}+bk_{i2})+ea_id_i\big)\bmod n.
$$

```lean
def share (s : Profile) (state : Secrets) (d : Nat) (m : Bytes)
    (raw : List Bytes) : Option Bytes := do
  let i := state.position
  let g := state.group
  guard (state.message = none ∨ state.message = some m)
  guard (raw[i]? = some state.pair)
  guard (0 < d ∧ d < n ∧ g.keys[i]? = some (compressed d))
  let r ← prepare s g m raw
  let k := (state.first + r.binding*state.second)%n
  let a ← g.weights[i]?
  let sᵢ := be 66 (response (signed k r.nonce.y) r.challenge (a*d))
  let _ ← checkShare g r i sᵢ
  return sᵢ
```

The [state transition](#registration-and-failure) is `attempt`.
It consumes the state and calls `share` for the calculation above.

### PartialSigVerify

**`PartialSigVerify(psig, i, session_ctx)` → true or false.** Rebuild
the session values from the ordered contributions. Parse exactly 66
bytes as $s_i<n$. Use the public key and both original nonce points
at position $i$. Accept zero if it satisfies the equation. Lean's
`checkShare` implements the inner check, called `PartialSigVerifyInternal`
in BIP 327. On success it returns the checked scalar for aggregation.

$$
s_iG\stackrel{?}{=}h(R_{i1}+bR_{i2})+ea_iP_i.
$$

```lean
def checkShare (g : Roster) (r : Round) (i : Nat) (raw : Bytes) : Option Nat := do
  let sᵢ := num raw
  guard (raw.size = 66 ∧ sᵢ < n)
  let (u,v) ← r.pairs[i]?
  let key ← unpack (← g.keys[i]?)
  let a ← g.weights[i]?
  let h := signed 1 r.nonce.y
  let diff := plus [times h u,times (h*r.binding) v,times (r.challenge*a) key,base ((n-sᵢ)%n)]
  guard (diff.z = 0)
  return sᵢ
```

### PartialSigAgg

**`PartialSigAgg(psigs, session_ctx)` → 132-byte signature.** Require
one partial signature for every position and check each with
`PartialSigVerify`. Sum the scalars modulo $n$. The final signature
is $(r,s)$ with $r=x(R)$. Run [`Verify`](schnorr.md#verification)
using `GetXonlyPubkey(keyagg_ctx)` and the same message.

$$
\begin{aligned}
s&=\left(\sum_i s_i\right)\bmod n, &\sigma&=X(R)\parallel S(s),\\
Q'&=\mathrm{lift}(X(Q),0), &e'&=H(\text{schnorr/challenge},X(R),X(Q),m),\\
W&=sG-e'Q'.
\end{aligned}
$$

```lean
def combine (s : Profile) (g : Roster) (m : Bytes) (pairs shares : List Bytes) :
    Option Bytes := do
  guard (shares.length = g.keys.length)
  let r ← prepare s g m pairs
  let responses ← shares.zipIdx.mapM fun (sᵢ,i) => checkShare g r i sᵢ
  let sig := be 66 r.nonce.x ++ be 66 (responses.sum%n)
  guard (verify s g.pk m sig)
  return sig
```

Reject unless W is finite, y(W) is even and X(W) equals the first
66 signature bytes. Return the 132-byte signature only on success.
For independent verification of a received signature, first check the
aggregate x-only key is 66 bytes, the signature is 132 bytes, the
nonce coordinate is below p and the response below n. Then apply the
same lift and final equation with the received bytes.

[Go](../../../internal/curve/musig.go) · [Lean two-party oracle](../../../lean/Spec.lean) ·
[Vectors](vectors.md)

**Aggregation theorem.** Write $A_i=a_iP_i$ and
$B_i=h(R_{i1}+bR_{i2})$. For any list of verified shares,

$$
\left(\sum_i s_i\bmod n\right)G-e\sum_i A_i=\sum_i B_i.
$$

### Registration and failure

A nonce pair occupies 134 bytes and a share occupies 66. Parse each
point and scalar using the shared canonical decoders. Reject duplicate
nonce pairs, missing participants and extra contributions. Match each
share to its signer and nonce pair. Abort if any verification equation
fails. Never return an aggregate from a subset of the roster.

In the [Go session](../../../schnorr/musig2/session.go), call
`NewSession` with `WithNonceReader` to run `NonceGen`. Add `WithMessage`
when the digest is known. Omit it to preprocess.
Send `PublicNonce()` and call `RegisterPubNonce` for each peer. After
`Sign`, pass each peer's partial signature to `CombineSig`. Once
aggregation succeeds, read the signature with `FinalSig()`.

The Go session accepts a 32-byte message. It registers peers in roster
order, skipping the local signer.
The underlying equations admit arbitrary byte strings. A caller with a
different message length must agree on a digest outside the Go session.
The first Sign attempt consumes the pair even on message mismatch.
The [Go registration proof](../../../lean-goose/Register.lean) checks
that a full roster, a malformed encoding or a repeated pair leaves the
nonce count and roster unchanged. Registration errors before signing
do not themselves call Sign. The [proof assumptions](../verification/overview.md#registering-a-peer-nonce)
include Go array equality and slice conversion.

The [draft proof](../../../lean/Registration.lean) characterizes all
four reasons to reject a submission. The roster is full, the pair
matches the local pair, a peer already registered it, or the encoding
is invalid. A valid encoding is exactly 134 bytes and both compressed
points must parse. Given a successful session trace, remove the local
pair and register the rest in order. Inserting the local pair again
recovers the exact list used by `Sign`.

**Local slot theorem.** Register each peer pair before signing.
For both nonce pairs and responses, insert the local contribution
$u$ at zero-based position $i$ in the list of peer values $V$.
Only assemble a complete list. The local slot always contains $u$.

$$
A=V[0:i]\parallel[u]\parallel V[i:],\qquad A[i]=u.
$$

```lean
def register (state : Secrets) (peers : List Bytes) (pair : Bytes) :
    Option (List Bytes) := do
  guard (peers.length + 1 < state.group.keys.length)
  guard (pair.size = 134 ∧ pair ≠ state.pair ∧ pair ∉ peers)
  let _ ← unpack (pair.extract 0 67)
  let _ ← unpack (pair.extract 67 134)
  return peers ++ [pair]

def assemble (count i : Nat) (own : Bytes) (peers : List Bytes) :
    Option (List Bytes) :=
  if i < count ∧ peers.length + 1 = count then
    some (peers.take i ++ [own] ++ peers.drop i)
  else none
```

**Consumption theorem.** Thread the returned state into the next
attempt. Even when validation fails, the returned state is empty.
This pure transition cannot enforce erasure or prevent a caller
from copying the old state.

$$
\mathrm{Attempt}(s,d,m,\mathbf N)=(\varnothing,\mathrm{result}).
$$

```lean
def attempt (s : Profile) (state : Option Secrets) (d : Nat)
    (m : Bytes) (pairs : List Bytes) : Option Secrets × Option Bytes :=
  (none, state.bind fun t => share s t d m pairs)
```

## Worked two-party example

For Alice and Bob, `KeyAgg([pk₁, pk₂])` assigns Bob the initial
coefficient one. Each runs `NonceGen` once. After exchanging the two
pairs they compute the same $U$, $V$ and $b$, then call `Sign` with
their own nonce state. Each can run `PartialSigAgg` on the two
checked responses. Reversing the keys at the first step would give
Alice the coefficient one and also change $L$.

The oracle below knows both private scalars d and f. It can compute
the aggregate point as (w·d + f)G before normalizing parity. Likewise
it computes the scalar sums u and v before multiplying by G. A real
peer receives only public points and signed responses from the other
participants. Never send a secret or a nonce scalar to an aggregator.

Here `compressed k` means C(kG), `signed x y` negates x modulo n for
odd y, and `response k e d` computes (k+e·d) mod n. The local name
`c` denotes the binding coefficient b above.

```lean
def musigPair (s : Profile) (d f : Nat) (m seedA seedB : Bytes)
    (preprocess : Bool := false) :
    List (String × Bytes) :=
  let a := compressed d
  let b := compressed f
  let l := derive s 64 "musig/list" [a ++ b]
  let w := hash s "musig/weight" [l,a]
  let q := base ((w*d+f)%n)
  let pk := be 66 q.x
  let nonce := fun (i : String) (seed : Bytes) (x : Nat) (key : Bytes) =>
    if preprocess then hash s ("musig/pre/nonce" ++ i) [seed,be 66 x,key,l,pk]
    else hash s ("musig/nonce" ++ i) [seed,be 66 x,key,l,pk,m]
  let a1 := nonce "1" seedA d a
  let a2 := nonce "2" seedA d a
  let b1 := nonce "1" seedB f b
  let b2 := nonce "2" seedB f b
  let u := (a1+b1)%n
  let v := (a2+b2)%n
  let c := hash s "musig/binding" [compressed u,compressed v,pk,m]
  let r := base ((u+c*v)%n)
  let rx := be 66 r.x
  let e := hash s "schnorr/challenge" [rx,pk,m]
  let share := fun (x y t : Nat) =>
    response (signed ((x+c*y)%n) r.y) e (signed t q.y)
  let s₁ := share a1 a2 (w*d%n)
  let s₂ := share b1 b2 f
  [("aggregate",pk), ("nonceA",compressed a1 ++ compressed a2),
   ("nonceB",compressed b1 ++ compressed b2), ("shareA",be 66 s₁),
   ("shareB",be 66 s₂), ("combined",rx ++ be 66 ((s₁+s₂)%n))]
```

Use scalars 3 and 5 in that order. Encode the message integer 1 and
freshness integers 8 and 9 as three 32-byte big-endian strings. These
small values are test fixtures. The aggregate x coordinate is

    005f19930644a01989d66d4e8acbda0f8fb473d1a90e540f1b963507a201918c
    c12ee4185d98e58577711d0c4e8789725edd75c3f0eeb5943a9d967e7703eb1c
    6382

The signature is

    0161f221673275e2d7916100967d67d3f8e7c0b7d4c8ee754979c486e5f5b75a
    3c0eb4eb827d970672a8c0251952e548ec3809cfc756326ed360eb2a971c63ab
    ed10011ee11eef23f52d936fb12ca3632f5c7aff10ba8c29ec4d49576d70293f
    a19a409bb0608c392aedaa8dbdfa73597abc047ad89b8f78fc0ae4a5db5bb7c7
    448a8454

The [session transcript](../../../testdata/session.txt) also contains
both nonce pairs and shares. The [preprocessing transcript](../../../testdata/preprocess.txt)
uses freshness inputs 10 and 11. Both signers learn the same message
at `Sign` and verify under the same aggregate key. The
[short-message transcript](../../../testdata/shake256.txt) exercises
the message-bound formulas on the seven bytes of ASCII `libp521`.

The [two-party proof](../../../lean/PairRecords.lean) checks all six
oracle records in either nonce mode. It assumes valid secrets, distinct
keys, 32-byte seeds, distinct pairs, nonzero coefficients and individual
nonces, and finite aggregate key, column sums and combined nonce.

<details>
<summary>Lean proof that the draft reproduces all six records</summary>

```lean
theorem pair_records (s : Profile) (d f : Nat) (m seedA seedB : Bytes)
    (preprocess : Bool) (hd : d < n) (hf : f < n) (nd : d ≠ 0) (nf : f ≠ 0)
    (la : seedA.size = 32) (lb : seedB.size = 32) :
  let a := compressed d
  let b := compressed f
  let l := derive s 64 "musig/list" [a ++ b]
  let w := hash s "musig/weight" [l,a]
  let key := (w*d+f)%n
  let q := base key
  let pk := be 66 q.x
  let nonce := fun (i : String) (seed : Bytes) (x : Nat) (pub : Bytes) =>
    if preprocess then hash s ("musig/pre/nonce" ++ i) [seed,be 66 x,pub,l,pk]
    else hash s ("musig/nonce" ++ i) [seed,be 66 x,pub,l,pk,m]
  let a1 := nonce "1" seedA d a
  let a2 := nonce "2" seedA d a
  let b1 := nonce "1" seedB f b
  let b2 := nonce "2" seedB f b
  let u := (a1+b1)%n
  let v := (a2+b2)%n
  let c := hash s "musig/binding" [compressed u,compressed v,pk,m]
  let k := (u+c*v)%n
  let records := musigPair s d f m seedA seedB preprocess
  let pairs := [compressed a1 ++ compressed a2,compressed b1 ++ compressed b2]
  let bound := if preprocess then none else some m
  [a,b].eraseDups = [a,b] → w ≠ 0 → key ≠ 0 →
  a1 ≠ 0 → a2 ≠ 0 → b1 ≠ 0 → b2 ≠ 0 →
  pairs.eraseDups = pairs → u ≠ 0 → v ≠ 0 → k ≠ 0 →
    ∃ g x y sa sb, roster s [a,b] = some g ∧
      records[0]? = some ("aggregate",g.pk) ∧
      start s g 0 d bound seedA = some x ∧ start s g 1 f bound seedB = some y ∧
      records[1]? = some ("nonceA",x.pair) ∧ records[2]? = some ("nonceB",y.pair) ∧
      attempt s (some x) d m [x.pair,y.pair] = (none,some sa) ∧
      attempt s (some y) f m [x.pair,y.pair] = (none,some sb) ∧
      records[3]? = some ("shareA",sa) ∧ records[4]? = some ("shareB",sb) ∧
      ∃ sig, combine s g m [x.pair,y.pair] [sa,sb] = some sig ∧
        records[5]? = some ("combined",sig) ∧ verify s g.pk m sig = true := by
  intro a b l w key q pk nonce a1 a2 b1 b2 u v c k records pairs bound
    distinct nw live na1 na2 nb1 nb2 unique nu nv nk
  let g : Roster := ⟨[a,b],[signed w q.y,signed 1 q.y],l,pk⟩
  let x : Secrets := ⟨a1,a2,compressed a1 ++ compressed a2,bound,g,0⟩
  let y : Secrets := ⟨b1,b2,compressed b1 ++ compressed b2,bound,g,1⟩
  have group : roster s [a,b] = some g := two_keys s d f hd hf nd nf distinct nw live
  have initA : start s g 0 d bound seedA = some x :=
    start_pair s g 0 d seedA m preprocess la hd nd rfl na1 na2
  have initB : start s g 1 f bound seedB = some y :=
    start_pair s g 1 f seedB m preprocess lb hf nf rfl nb1 nb2
  have small (i seed z pub) : nonce i seed z pub < n := by
    unfold nonce
    split <;> exact Nat.mod_lt _ prime_n.pos
  let r := base k
  let e := hash s "schnorr/challenge" [be 66 r.x,pk,m]
  let round : Round := ⟨[(base a1,base a2),(base b1,base b2)],c,r,e⟩
  have prep : prepare s g m pairs = some round := two_pairs s g m a1 a2 b1 b2 rfl
    (small _ _ _ _) (small _ _ _ _) (small _ _ _ _) (small _ _ _ _)
    na1 na2 nb1 nb2 unique nu nv nk
  have msg : bound = none ∨ bound = some m := by cases preprocess <;> simp [bound]
  have one := attempt_exact s g 0 d bound seedA m x pairs round (signed w q.y)
    initA msg rfl prep rfl
  have two := attempt_exact s g 1 f bound seedB m y pairs round (signed 1 q.y)
    initB msg rfl prep rfl
  dsimp only at one two
  rw [adjusted _ _ _ _ _ (show w < n from Nat.mod_lt _ prime_n.pos)] at one
  rw [adjusted _ _ 1 _ _ (by decide),one_mul,Nat.mod_eq_of_lt hf] at two
  refine ⟨g,x,y,_,_,group,rfl,initA,initB,rfl,rfl,one,two,rfl,rfl,?_⟩
  have left := local_response g round 0 d a1 a2 (signed w q.y)
    ⟨Nat.pos_of_ne_zero nd,hd⟩ (small _ _ _ _) (small _ _ _ _) rfl rfl rfl
  have right := local_response g round 1 f b1 b2 (signed 1 q.y)
    ⟨Nat.pos_of_ne_zero nf,hf⟩ (small _ _ _ _) (small _ _ _ _) rfl rfl rfl
  dsimp only at left right
  rw [adjusted _ _ _ _ _ (show w < n from Nat.mod_lt _ prime_n.pos)] at left
  rw [adjusted _ _ 1 _ _ (by decide),one_mul,Nat.mod_eq_of_lt hf] at right
  let share := fun (i j z : Nat) => response (signed ((i+c*j)%n) r.y) e (signed z q.y)
  let sig := be 66 r.x ++ be 66 ((share a1 a2 (w*d%n) + share b1 b2 f)%n)
  have output : records[5]? = some ("combined",sig) := rfl
  obtain ⟨_,rx,z,hr,hz,wire,pass⟩ := pair_signature s d f m seedA seedB preprocess hf live nk
  have same := congrArg Prod.snd (Option.some.inj (output.symm.trans wire))
  have valid : verify s g.pk m sig = true := by
    change sig = rx ++ z at same
    rw [same]
    exact (verify_iff s pk m rx z (by simp [pk,be]) hr hz).mpr pass
  exact ⟨sig,combine_two s g m pairs round _ _ _ _ rfl prep left right valid,output,valid⟩
```

</details>

## Rationale

Hashing compressed keys preserves parity until after aggregation.
Changing the order changes L and can change which signer receives unit
weight. The optional Go sort orders compressed encodings lexicographically
before computing L. All participants must agree on that order.

Both nonce scalars use the same fresh input with different tags. The
binding coefficient commits to both aggregate commitments, the aggregate
key and the message. Every participant uses the same sign h. Summing
the share equations gives the verification equation of P521-Schnorr.
A separate challenge format here would break that property.

## Compatibility and security considerations

This format cannot exchange keys, nonces or shares with BIP 327.
It excludes repeated signer keys, key tweaks and infinite aggregate
commitments. The Go session shares its consumption state across copies.
Serialize session access. That state cannot survive a restored process
snapshot or make a repeated random stream safe. Discard the session on
abort and start a new one with fresh randomness.

When preprocessing, associate the session with exactly one intended
signing operation. A published pair does not authorize a particular
update. Validate the commitment and digest before signing. If a
restart makes it unclear whether a pair was used, discard it and
exchange fresh nonces. The Go API provides no durable nonce store or
rollback protection.

For a valid NonceGen request, assume both nonce addresses are absent
from the ideal oracle cache. Put $M=256^{66}$, $Q=\lfloor M/n\rfloor$
and $\rho=(Q+1)/M$. Then [`fresh_success`](../../../lean-vcv/FreshDraw.lean)
gives probability $(1-\rho)^2$ that both nonce scalars are nonzero.
A fresh seed alone does not establish the two cache misses.

In the [adaptive experiment](../verification/vcvio.md#can-one-table-explain-the-whole-session),
a caller chooses each command after seeing earlier replies. Each
history of the cached game from an empty state has a replay with
a single fixed nonce table. If NonceGen draws two new blocks even
on a cache hit, [`fresh_replay_bound`](../../../lean-vcv/MuSigReplay.lean)
bounds the probability of a history with no consistent replay by
$s(s-1)/2^{256}$ for $s$ commands. This assumes independent uniform
seed draws and length fields that fit the framing. The experiment
keeps the binding and challenge hashes fixed. Unforgeability against
malicious co-signers remains open.

For the SHAKE256 profile the [converse](../verification/vcvio.md#does-every-replay-occur-in-the-game)
also holds. A consistent replay from an empty state gives a possible
history in the cached game. [`session_support`](../../../lean-vcv/MuSigReach.lean)
realizes the local pair and share from a successful session trace
for matching consecutive start and finish commands. When the game
resumes, the proof assumes all existing cache entries agree with
SHAKE256. This says nothing about the relative probabilities of
those histories.

The [public history proof](../verification/vcvio.md#which-session-produced-this-share)
checks each successful share against the roster slot, message
policy and pair from its own NonceGen call. A failed signing attempt
also consumes an allocated handle. These properties hold in both
nonce games, even when the caller interleaves sessions. The proof
distinguishes handles. It does not require different sessions to
produce distinct nonce points.

### Which signatures count as fresh?

In the [signing game](../verification/vcvio.md#when-do-the-freshness-rules-disagree),
a release occurs when the signer returns a share for the message.
Publishing a nonce pair or rejecting a request doesn't count. We can
exclude signatures on the same message for the exact ordered roster
or for any roster with the same x-only aggregate key.

Let $O$ and $A$ denote wins under those two rules, respectively. Let
$C$ denote a release for this message on a different roster with the
same aggregate key. The [Lean proof](../../../lean-vcv/MuSigScope.lean)
accounts for the difference without assuming a collision bound.

$$
\Pr[O] = \Pr[A] + \Pr[O \land C].
$$

```lean
def Target.CrossRelease (goal : Target) (sp : Profile) (a : Strategy)
    (history : List Reply) : Prop :=
  ∃ g t, roster sp goal.keys = some g ∧ roster sp t.keys = some t ∧
    g.keys ≠ t.keys ∧ g.pk = t.pk ∧ Released a history t goal.message
```

The [live signer](../../../lean-vcv/MuSigLive.lean) reads the same
challenge table as the player and verifier. For $u$ commands, at most
$q$ challenge queries per command and $v$ at output, we allow
$L=u(q+1)+v+1$ reads. The extra read per command covers Sign and the
last read covers verification.

Fix the signing key, nonce sampler, freshness rule and bounded player.
Let $p$ be this player's win probability when a new challenge address gets
66 independent uniform bytes reduced modulo $n$. Only the resulting
scalar is visible through this interface. Let $\delta$ be the
[one-draw distance](../verification/vcvio.md#where-the-wide-reduction-costs-probability).
With $e=\max(0,p-L\delta)$, the [uniform replay fork](../verification/vcvio.md#what-does-a-replay-fork-recover)
returns two accepting traces and the aggregate scalar with probability
at least

$$
e\max\left(0,\frac{e}{L}-\frac{1}{n}\right).
$$

[`averaged_bound`](../verification/vcvio.md#what-if-we-draw-the-key-and-player-first)
also gives this bound for the mean win probability over signing keys
and player choices with a common budget. The two traces keep the
same setup, message, aggregate key and nonce, with distinct challenges.

### What if a peer reads the XOF bytes?

The [byte experiment](../verification/vcvio.md#can-a-peer-read-the-challenge-bytes)
allows arbitrary inputs and prefixes up to $66+t$ bytes for any fixed
$t\ge 0$. At a canonical challenge address the signer reduces the
first 66 bytes. A peer that already read 32 bytes can check that
prefix against a longer answer. The peer carries private memory
between commands and into its final output. It can retain the prefix
without querying the oracle again.

```lean
def prefixAt (tail : Nat) (x : Bytes) (len : Fin (66+tail+1)) :
    OracleComp (Source tail) Bytes :=
  (fun v : Raw tail => rawPrefix v len.val) <$>
    (liftM ((Source tail).query (.inr x)) : OracleComp (Source tail) _)
```

The same bound applies with $p$ measured in this byte experiment.
The player budgets $q$ and $v$ count reads of canonical challenge
addresses, even when the player chose the bytes before constructing
a roster. Repeated reads count against the budget but reuse the same
answer. The extra slots still cover the signer and final verifier.
See [the proof for one setup](#proof-of-the-byte-experiment-bound)
and [the average over setups](../../../lean-vcv/MuSigRawLive.lean).

Use `.shared` in `raw_live_bound` to run NonceGen and Probe on the
same table as the peer and the challenge verifier. A valid NonceGen
reads both slots before checking for zero. Each slot takes the first
66 bytes of its own response. If a peer has already queried that
input, the signer gets the existing bytes.

```lean
def nonceDraw (tail : Nat) (id : String) (m : Option Bytes) (j : Slot) (parts : List Bytes) :
    OracleComp (Source tail) Draw :=
  (fun v : Raw tail => v.1) <$>
    (liftM ((Source tail).query (.inr (Security.query id 66 (label m j) parts))) :
      OracleComp (Source tail) _)
```

The [nonce labels](#proof-of-the-byte-experiment-bound) consume zero
challenge slots. The experiment leaves nonce draws in their actual
wide distribution. Choosing `.separate` recovers the earlier game
with a private nonce cache and its own Probe interface.

The signer still knows its private key. Roster weights and the
binding coefficient use the fixed profile. Simulating the signer from its public key, sharing one
XOF across all purposes and isolating the individual signer's scalar
remain open.

## Open questions

Which freshness rule should the draft require? Applications can
authenticate an ordered signer list, while the final Schnorr verifier
sees only the aggregate key.

### Should the aggregate preserve parity?

Under [P2MR](https://bips.dev/360/) the output commits to the script
tree. A leaf can specify the aggregate key format independently of
the output size. We already exchange compressed participant keys and
two compressed nonces per signer. Should we preserve parity through
aggregation too?

* With $C(Q_0)$, keep $a_i=w_i$ even when the aggregate has odd y.
  This removes the aggregate sign adjustment from every share and
  its verification. An x-only final nonce still requires $h$.
* With $C(T)$ as well, use $h=1$ and commit to the actual nonce
  parity in the final signature. The verifier must check that parity.
* A [packed encoding](schnorr.md#do-we-still-want-x-only-keys-and-nonces)
  could carry both signs with the current byte counts. Would avoiding
  another wire format be worth two extra witness bytes for a leaf
  containing one key and a spend revealing one signature?

The roster hash already includes parity. A new profile must also
bind the full aggregate key in nonce derivation, binding and challenge
hashes, and commit to the chosen final nonce encoding in the challenge.
Compare odd-key and odd-nonce cases across independent signers before
changing the shared Schnorr verifier. No alternative is enabled here.

### Other decisions

* How should a hardware signer persist nonce consumption across crashes,
  backups and concurrent requests?
* Should an application commit to the sorted roster or preserve an
  externally specified order? Which layer authenticates peer positions?
* Should a future profile use HKDF-SHA512 for secret nonces while
  retaining SHAKE256 for list hashes, weights and binding coefficients?
  How should that choice enter the shared Schnorr challenge?
* Which restrictions can be relaxed with a separate security analysis,
  particularly tweaks and the handling of aggregate infinity?

## Reference implementation and tests

[Context](../../../schnorr/musig2/context.go) checks the roster.
[aggregate_verified](../../../lean/Coordinates.lean) combines any list of
valid share equations given adjusted nonces and keys. It leaves generation,
message binding and single use to separate proofs. Run
`go test -run 'TestSessionVectors|TestPreprocessedSession|TestThreeSigners' .` for the
[two-party transcript](vectors.md) and three-party state transitions.

## Proofs

Each block comes from the linked Lean module. The first two proofs
cover the executable draft. The [Go proofs](../../../lean-goose/ShareWire.lean)
use the same projective share equation in a separate build.

<details>
<summary>Partial signature verification for a decoded signer</summary>

[DraftShare.lean](../../../lean/DraftShare.lean) assumes matching
key, nonce and coefficient slots.

```lean
theorem checkShare_exact (g : Roster) (r : Round) (i : Nat) (raw : Bytes)
    (key first second : Triple) (w : Nat) (tag : UInt8) (bs : Bytes)
    (keyAt : g.keys[i]? = some (#[tag] ++ bs)) (width : bs.size = 66)
    (parsed : Triple.decoded tag bs key) (weight : g.weights[i]? = some w)
    (pair : r.pairs[i]? = some (affinePoint (Batch.value first),affinePoint (Batch.value second)))
    (a : represents first.coords (Batch.value first))
    (c : represents second.coords (Batch.value second)) (bound : r.binding < n) :
    checkShare g r i raw = some (num raw) ↔
      raw.size = 66 ∧ num raw < n ∧
      Triple.shareCheck key first second (num raw) r.binding r.challenge w (r.nonce.y%2) := by
  obtain ⟨_,_,_,_,rep⟩ := Triple.decoded_represents _ _ _ parsed
  have k : represents key.coords (Batch.value key) := by
    rw [Batch.value_eq _ _ rep]
    exact rep
  by_cases ok : raw.size = 66 ∧ num raw < n
  case neg =>
    rw [← and_assoc,iff_false_intro (mt And.left ok)]
    simp [checkShare,guard,ok]
  rw [and_iff_right ok.1,and_iff_right ok.2,Triple.share_check_correct _ _ _ _ _ _ _ _ k a c ok.2 bound]
  have diff := difference_zero (Batch.value key) (Batch.value first) (Batch.value second)
    (num raw) r.binding r.challenge w r.nonce.y ok.2
  dsimp only at diff
  rw [← diff]
  simp only [checkShare,ok.1,ok.2,and_self,guard_true,pure_bind,pair,keyAt,weight,
    Option.bind_eq_bind,Option.bind_some,unpack_decoded tag bs key width parsed]
  unfold guard
  split
  · rename_i yes
    exact iff_of_true rfl yes
  · rename_i no
    exact iff_of_false (by intro eq; contradiction) no
```

</details>

<details>
<summary>Which bytes the combiner returns</summary>

[DraftShare.lean](../../../lean/DraftShare.lean) keeps the preparation
and final acceptance checks in the statement.

```lean
theorem combine_exact (sp : Profile) (g : Roster) (m : Bytes)
    (pairs shares : List Bytes) (sig : Bytes) (width : g.pk.size = 66) :
    combine sp g m pairs shares = some sig ↔
      shares.length = g.keys.length ∧ ∃ r, prepare sp g m pairs = some r ∧
        (∀ p ∈ shares.zipIdx, checkShare g r p.2 p.1 = some (num p.1)) ∧
        let rx := be 66 r.nonce.x
        let s := be 66 ((shares.map num).sum%n)
        Triple.accepts sp g.pk m rx s ∧ sig = rx ++ s := by
  by_cases size : shares.length = g.keys.length
  case neg => simp [combine,guard,size]
  rw [and_iff_right size]
  simp only [combine,size,guard_true,pure_bind,Option.bind_eq_bind,Option.bind_eq_some_iff,
    responses_exact]
  have order : shares.zipIdx.map (fun p => num p.1) = shares.map num := by
    rw [show (fun p : Bytes × Nat => num p.1) = num ∘ Prod.fst from rfl,
      ← List.map_map,List.zipIdx_map_fst]
  rw [order]
  constructor
  · rintro ⟨r,round,zs,⟨rfl,valid⟩,_,test,wire⟩
    refine ⟨r,round,valid,?_,(Option.some.inj wire).symm⟩
    unfold guard at test
    split at test
    · rename_i yes
      exact (verify_iff sp g.pk m _ _ width (by simp [be]) (by simp [be])).mp yes
    contradiction
  · rintro ⟨r,round,valid,pass,rfl⟩
    have yes := (verify_iff sp g.pk m (be 66 r.nonce.x) (be 66 ((shares.map num).sum%n))
      width (by simp [be]) (by simp [be])).mpr pass
    refine ⟨r,round,_,⟨rfl,valid⟩,(),?_,rfl⟩
    rw [yes]
    rfl
```

</details>

<details>
<summary>Why lifting a valid coordinate recovers the requested point</summary>

[Coordinates.lean](../../../lean/Coordinates.lean)

```lean
theorem root_check (x : K) :
    (x^(2^519 : Nat))^2 = x ↔ ∃ y : K, y^2 = x := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨y,rfl⟩
    rw [← pow_mul, ← pow_mul, show 2 * (2^519 * 2) = modulus+1 by decide,
      pow_succ, ZMod.pow_card, sq]
```

[Coordinates.lean](../../../lean/Coordinates.lean)

```lean
theorem lift_recovers {x y : K} (h : curve.Nonsingular x y) :
    let r := (x^3-3*x+curve.a₆)^(2^519 : Nat)
    (if r.val % 2 = y.val % 2 then r else -r) = y := by
  have hy : y ≠ 0 := by
    intro e
    exact no_vertical_tangent h (by simp [e])
  have sqr := (root_check _).mpr ⟨y,cubic h⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sqr.trans (cubic h).symm) with e | e
  · dsimp only
    rw [e,ite_eq_left rfl]
  · dsimp only
    rw [e,parity_flip y hy,neg_neg,ite_eq_right (by omega)]
```

</details>

<details>
<summary>All verified shares aggregate</summary>

[Coordinates.lean](../../../lean/Coordinates.lean)

```lean
theorem aggregate_verified (xs : List Share) (e : Nat)
    (valid : ∀ s ∈ xs, s.response • generator = s.nonce + e • s.key) :
    ((xs.map Share.response).sum % n) • generator - e • (xs.map Share.key).sum =
      (xs.map Share.nonce).sum := by
  rw [reduce_action generator generator_annihilated,sub_eq_iff_eq_add]
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons,List.sum_cons,add_smul]
    rw [valid s (by simp),ih (fun a ha => valid a (by simp [ha])),add_add_add_comm,nsmul_add]
```

</details>

<details>
<summary>Peers cannot overwrite the local slot</summary>

[Drafts.lean](../../../lean/Drafts.lean)

```lean
theorem local_slot (count i : Nat) (own : Bytes) (peers xs : List Bytes)
    (h : assemble count i own peers = some xs) : xs[i]? = some own := by
  by_cases ok : i < count ∧ peers.length + 1 = count
  · simp [assemble,ok] at h
    subst xs
    obtain ⟨hi,hlen⟩ := ok
    have len : (peers.take i).length = i := by simp; omega
    rw [List.getElem?_append_right (by omega), len, Nat.sub_self]
    rfl
  · simp [assemble,ok] at h
```

</details>

<details>
<summary>A signing attempt consumes the state and rejects a conflicting digest</summary>

[Drafts.lean](../../../lean/Drafts.lean)

```lean
theorem wrong_message (s : Profile) (state : Secrets) (d : Nat)
    (m fixed : Bytes) (pairs : List Bytes) (bound : state.message = some fixed)
    (different : fixed ≠ m) :
    attempt s (some state) d m pairs = (none,none) := by
  simp [attempt,share,bound,different,guard]

theorem consumed (s : Profile) (state : Option Secrets) (d : Nat)
    (m : Bytes) (pairs : List Bytes) :
    (attempt s state d m pairs).1 = none := by
  rfl
```

</details>

<details>
<summary>Signing with a matching local nonce pair</summary>

[DraftAttempt.lean](../../../lean/DraftAttempt.lean) covers both
nonce modes. The signer must occupy its assigned slot and honor any
message binding. After successful setup, preparation and weight
lookup, the local response passes the partial check. A callback trace with
the same scalar inputs yields the same bytes.

```lean
theorem attempt_exact (sp : Profile) (g : Roster) (i d : Nat) (bound : Option Bytes)
    (fresh m : Bytes) (t : Secrets) (pairs : List Bytes) (r : Round) (w : Nat)
    (ok : start sp g i d bound fresh = some t) (matchesMsg : bound = none ∨ bound = some m)
    (slot : pairs[i]? = some t.pair) (prepared : prepare sp g m pairs = some r)
    (weight : g.weights[i]? = some w) :
    let k := (t.first + r.binding*t.second)%n
    attempt sp (some t) d m pairs =
      (none,some (be 66 (response (signed k r.nonce.y) r.challenge (w*d)))) := by
  obtain ⟨hd,key,ha,hc,pair,group,msg,pos⟩ := started sp g i d bound fresh t ok
  have data := pair_at sp g m pairs r i t.first t.second ha hc (slot.trans (congrArg some pair)) prepared
  have check := local_response g r i d t.first t.second w hd ha.2 hc.2 key data.1 weight
  simp only [attempt,share,group,msg,pos,matchesMsg,slot,hd.1,hd.2,key,and_self,guard_true,
    Option.bind_eq_bind,Option.bind_some,prepared,weight,check]
  rfl

-- Use the Go callback's output directly. The binding bound follows
-- from preparation, and the sign bit is the final nonce's parity.
theorem attempt_finish (sp : Profile) (g : Roster) (i d : Nat) (bound : Option Bytes)
    (fresh m : Bytes) (t : Secrets) (pairs : List Bytes) (r : Round) (w : Nat)
    (ok : start sp g i d bound fresh = some t) (matchesMsg : bound = none ∨ bound = some m)
    (slot : pairs[i]? = some t.pair) (prepared : prepare sp g m pairs = some r)
    (weight : g.weights[i]? = some w) (out : Option Bytes)
    (trace : Triple.finishTrace d t.first t.second r.binding r.challenge w (r.nonce.y%2) out) :
    attempt sp (some t) d m pairs = (none,out) := by
  obtain ⟨hd,_,ha,hc,pair,_⟩ := started sp g i d bound fresh t ok
  have data := pair_at sp g m pairs r i t.first t.second ha hc (slot.trans (congrArg some pair)) prepared
  rw [attempt_exact sp g i d bound fresh m t pairs r w ok matchesMsg slot prepared weight,
    Triple.finish_exact _ _ _ _ _ _ _ _ hd.2 ha.2 hc.2 data.2 (by omega) trace]
  simp only [signed,Nat.mod_mod]
```

</details>

<details>
<summary>When can signing fail after a successful start?</summary>

For a roster built by the draft, every signer has a weight. Once
`assemble` puts the local pair in its slot, signing succeeds exactly
when the message respects the binding and `prepare` succeeds. The
[proof](../../../lean/DraftAttempt.lean) derives the local check
from the response equation.

```lean
theorem attempt_success (sp : Profile) (keys : List Bytes) (g : Roster) (i d : Nat)
    (bound : Option Bytes) (fresh m : Bytes) (t : Secrets) (pairs : List Bytes)
    (made : roster sp keys = some g) (ok : start sp g i d bound fresh = some t) :
    (attempt sp (some t) d m pairs).2.isSome ↔
      (bound = none ∨ bound = some m) ∧ pairs[i]? = some t.pair ∧
      (prepare sp g m pairs).isSome := by
  obtain ⟨_,key,_,_,_,group,msg,pos⟩ := started sp g i d bound fresh t ok
  constructor
  · intro good
    obtain ⟨z,h⟩ := Option.isSome_iff_exists.mp good
    change share sp t d m pairs = some z at h
    unfold share at h
    simp only [pos,group,msg] at h
    obtain ⟨_,hm,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,slot,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨r,prep,_⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨accepted hm,accepted slot,Option.isSome_iff_exists.mpr ⟨r,prep⟩⟩
  · rintro ⟨matchesMsg,slot,valid⟩
    obtain ⟨r,prep⟩ := Option.isSome_iff_exists.mp valid
    have idx : i < g.weights.length := by
      rw [roster_lengths sp keys g made]
      exact List.getElem?_eq_some_iff.mp key |>.choose
    rw [attempt_exact sp g i d bound fresh m t pairs r g.weights[i] ok matchesMsg slot
      prep (List.getElem?_eq_getElem idx)]
    rfl

theorem assembled_success (sp : Profile) (keys : List Bytes) (g : Roster) (i d : Nat)
    (bound : Option Bytes) (fresh m : Bytes) (t : Secrets) (peers pairs : List Bytes)
    (made : roster sp keys = some g) (ok : start sp g i d bound fresh = some t)
    (full : assemble g.keys.length i t.pair peers = some pairs) :
    (attempt sp (some t) d m pairs).2.isSome ↔
      (bound = none ∨ bound = some m) ∧ (prepare sp g m pairs).isSome := by
  rw [attempt_success sp keys g i d bound fresh m t pairs made ok,
    and_iff_right (local_slot _ _ _ _ _ full)]
```

</details>

<details>
<summary>Why the local response matches its slot in a checked round</summary>

[SessionRound.lean](../../../lean/SessionRound.lean) fixes the signer
index and the start and finish traces. Two responses $s$ and $s'$
that satisfy the same partial equation give $(s-s')G=0$. Since $G$
has order $n$ and both responses lie in $[0,n)$, the bytes coincide.

```lean
theorem unique_share (s : RawSigner) (parity b e odd z : Nat)
    (ready : s.ready parity b e odd) (bound : b < n) (small : z < n)
    (ok : shareCheck s.key s.first s.second z b e s.weight odd) : z = s.z := by
  obtain ⟨key,u,v,_,_,sz,test⟩ := ready
  have hk := (parsed_finite _ key).1
  have hu := (parsed_finite _ u).1
  have hv := (parsed_finite _ v).1
  have x := (share_check_correct _ _ _ _ _ _ _ _ hk hu hv small bound).mp ok
  have y := (share_check_correct _ _ _ _ _ _ _ _ hk hu hv sz bound).mp test
  apply Batch.unique_weight generator (-(s.z • generator)) (by intro h; cases h) small sz
  · rw [x,y,add_neg_cancel]
  · exact add_neg_cancel _

theorem local_slot_result (sp : Profile) (pk m rx : Bytes) (xs : List RawSigner)
    (keys pairs shares : List Bytes) (b e odd total : Nat)
    (size : 2 ≤ keys.length) (distinct : keys.eraseDups = keys)
    (unique : pairs.eraseDups = pairs)
    (inputs : roundInputs sp keys pairs shares xs)
    (checked : checkedRound sp pk m rx xs b e odd total)
    (i : Nat) (s : RawSigner) (atSigner : xs[i]? = some s)
    (sk fresh : Bytes) (bound : Option Bytes) (a c : Nat) (pair : Bytes)
    (init : startTrace sp (roundGroup sp keys xs pk) i sk fresh bound a c (some pair))
    (matchesMsg : bound = none ∨ bound = some m)
    (slot : pairs[i]? = some pair) (out : Option Bytes)
    (trace : finishTrace (num sk) a c b e s.weight odd out) :
    roster sp keys = some (roundGroup sp keys xs pk) ∧
    attempt sp (start sp (roundGroup sp keys xs pk) i (num sk) bound fresh) (num sk) m pairs =
      (none,out) ∧ out = shares[i]? ∧
    (roster sp keys).bind (fun g => combine sp g m pairs shares) =
      some (rx ++ be 66 total) := by
  have final := original_combination sp pk m rx xs keys pairs shares b e odd total
    size distinct unique inputs checked
  have count := inputs.1
  obtain ⟨ks,ps,zs,coeff,nz⟩ := recover_inputs sp keys pairs shares xs inputs
  rw [count] at size
  subst keys pairs shares
  let g := roundGroup sp (keyBytes xs) xs pk
  have ready := checked.2.2.2.1
  have points : ∀ x ∈ xs, parsed x.first ∧ parsed x.second :=
    fun x hx => ⟨(ready x hx).2.1,(ready x hx).2.2.1⟩
  obtain ⟨r,prep,atPairs,binding,challenge,sign,_⟩ :=
    prepare_round sp g m rx xs b e odd count.symm unique points checked.2.2.1
  have atWeight : g.weights[i]? = some s.weight := by
    simp [g,roundGroup,atSigner]
  have callback := trace
  rw [← binding,← challenge,← sign] at callback
  have done := start_finish sp g i sk fresh m bound a c pair _ r _ out init matchesMsg
    slot prep atWeight callback
  refine ⟨roster_round sp pk m rx xs b e odd total size distinct coeff nz checked,done,?_,final⟩
  let t : Secrets := ⟨a,c,pair,bound,g,i⟩
  have ok : start sp g i (num sk) bound fresh = some t := start_exact _ _ _ _ _ _ _ _ _ init
  rw [ok] at done
  have generated := attempt_exact sp g i _ bound fresh m t _ r _ ok matchesMsg slot prep atWeight
  -- The local check must succeed before uniqueness can identify its bytes.
  have bytes := congrArg Prod.snd (done.symm.trans generated)
  dsimp only at bytes
  obtain ⟨bs,output⟩ : ∃ bs, out = some bs := ⟨_,bytes⟩
  rw [output] at done ⊢
  have valid := submitted _ _ _ _ _ _ _ prep done
  have hs := ready s (List.mem_of_getElem? atSigner)
  obtain ⟨tag,body,wire,len,parse⟩ := reencode _ hs.1
  have atKey : g.keys[i]? = some (#[tag] ++ body) := by
    simp only [g,roundGroup,keyBytes,List.getElem?_map,atSigner,Option.map_some,wire]
  have atPair : r.pairs[i]? = some (pairPoints s) := by
    rw [atPairs,List.getElem?_map,atSigner]; rfl
  have hb : b < n := by
    obtain ⟨_,_,_,_,hashEq,_⟩ := checked.2.2.1
    rw [hashEq]
    exact Nat.mod_lt _ prime_n.pos
  obtain ⟨width,small,pass⟩ := (checkShare_exact g r i bs s.key s.first s.second
    s.weight tag body atKey len parse atWeight atPair (parsed_finite _ hs.2.1).1
    (parsed_finite _ hs.2.2.1).1 (binding.symm ▸ hb)).mp valid
  rw [binding,challenge,sign] at pass
  have equal := unique_share _ _ _ _ _ _ hs hb small pass
  rw [List.getElem?_map,atSigner,Option.map_some,responseBytes,← equal,← width,be_num]
```

</details>

<details>
<summary>Combining a checked projective round</summary>

[DraftRound.lean](../../../lean/DraftRound.lean) reconstructs the
inputs from decoded points and scalars. Given matching keys, signed
weights and distinct nonce pairs, the checked shares imply that
the final signature passes verification.

```lean
theorem combine_round (sp : Profile) (g : Roster) (m rx : Bytes) (xs : List RawSigner)
    (b e odd total : Nat)
    (keys : g.keys = xs.map (fun s => pack (materialize s.key)))
    (weights : g.weights = xs.map RawSigner.weight)
    (unique : (xs.map pairBytes).eraseDups = xs.map pairBytes)
    (checked : checkedRound sp g.pk m rx xs b e odd total) :
    combine sp g m (xs.map pairBytes) (xs.map responseBytes) =
      some (rx ++ be 66 total) := by
  have pass := checked_round_accepted _ _ _ _ _ _ _ _ _ checked
  obtain ⟨_,pk,trace,ready,sum⟩ := checked
  have count : xs.length = g.keys.length := by rw [keys,List.length_map]
  have parsedPairs : ∀ s ∈ xs, parsed s.first ∧ parsed s.second :=
    fun s hs => ⟨(ready s hs).2.1,(ready s hs).2.2.1⟩
  obtain ⟨r,prep,pairs,binding,challenge,sign,x⟩ :=
    prepare_round sp g m rx xs b e odd count unique parsedPairs trace
  have width : g.pk.size = 66 := by rw [pk]; simp [be]
  have hb : r.binding < n := by
    obtain ⟨_,_,_,_,hashEq,_⟩ := trace
    rw [binding,hashEq]
    exact Nat.mod_lt _ prime_n.pos
  have decode : (xs.map responseBytes).map num = xs.map RawSigner.z := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s hs
    have small := (ready s hs).2.2.2.2.2.1
    exact num_be 66 s.z (lt_trans small (by decide))
  have result : ((xs.map responseBytes).map num).sum%n = total := by
    rw [sum,raw_total xs 0 (by decide),Nat.zero_add,decode]
  apply (combine_exact sp g m _ _ _ width).mpr
  refine ⟨by rw [List.length_map,count],r,prep,?_,?_⟩
  · rintro ⟨bs,i⟩ member
    have slot := List.mem_zipIdx_iff_getElem?.mp member
    simp only [List.getElem?_map] at slot
    obtain ⟨s,idx,rfl⟩ := Option.map_eq_some_iff.mp slot
    have hs := List.mem_of_getElem? idx
    obtain ⟨key,first,second,_,_,small,test⟩ := ready s hs
    obtain ⟨tag,body,wire,len,parse⟩ := reencode _ key
    have atKey : g.keys[i]? = some (#[tag] ++ body) := by
      rw [keys,List.getElem?_map,idx,Option.map_some,wire]
    have atWeight : g.weights[i]? = some s.weight := by
      rw [weights,List.getElem?_map,idx]; rfl
    have atPair : r.pairs[i]? = some (pairPoints s) := by
      rw [pairs,List.getElem?_map,idx]; rfl
    apply (checkShare_exact g r i (responseBytes s) s.key s.first s.second s.weight tag body
      atKey len parse atWeight atPair (parsed_finite _ first).1 (parsed_finite _ second).1 hb).mpr
    rw [responseBytes,num_be _ _ (lt_trans small (by decide)),binding,challenge,sign]
    exact ⟨by simp [be],small,test⟩
  · dsimp only
    rw [x,result]
    exact ⟨pass,rfl⟩
```

</details>

<details>
<summary>Recomputing the roster before combination</summary>

[DraftRoster.lean](../../../lean/DraftRoster.lean) starts with the
ordered key coefficients, including the second signer's unit
coefficient. The calculation derives the adjusted weights and
aggregate key before applying the previous result.

```lean
theorem checked_combination (sp : Profile) (pk m rx : Bytes) (xs : List RawSigner)
    (b e odd total : Nat)
    (size : 2 ≤ xs.length) (distinct : (keyBytes xs).eraseDups = keyBytes xs)
    (hashes : coefficients sp (keyBytes xs) = xs.map RawSigner.coefficient)
    (nz : ∀ s ∈ xs, s.coefficient ≠ 0)
    (unique : (xs.map pairBytes).eraseDups = xs.map pairBytes)
    (checked : checkedRound sp pk m rx xs b e odd total) :
    (roster sp (keyBytes xs)).bind (fun g =>
      combine sp g m (xs.map pairBytes) (xs.map responseBytes)) =
        some (rx ++ be 66 total) := by
  rw [roster_round sp pk m rx xs b e odd total size distinct hashes nz checked,
    Option.bind_some]
  exact combine_round sp _ m rx xs b e odd total rfl rfl unique checked
```

</details>

<details>
<summary>Registration failures and replay of the successful session</summary>

```lean
def readable (p : Bytes) :=
  p.size = 134 ∧ (unpack (p.extract 0 67)).isSome = true ∧
    (unpack (p.extract 67 134)).isSome = true

theorem register_rejected (t : Secrets) (peers : List Bytes) (p : Bytes) :
    register t peers p = none ↔ t.group.keys.length ≤ peers.length + 1 ∨
      p = t.pair ∨ p ∈ peers ∨ ¬ readable p := by
  by_cases room : peers.length + 1 < t.group.keys.length
  · by_cases fresh : p.size = 134 ∧ p ≠ t.pair ∧ p ∉ peers
    · obtain ⟨w,other,unused⟩ := fresh
      cases a : unpack (p.extract 0 67) <;> cases b : unpack (p.extract 67 134) <;>
        simp [register,readable,guard,room,w,other,unused,a,b,Nat.not_le_of_lt room]
    simp [register,readable,guard,room,fresh]
    grind
  simp [register,guard,room,Nat.le_of_not_lt room]

theorem registration (sp : Profile) (t : Secrets) (d : Nat) (m : Bytes)
    (pairs : List Bytes) (z : Bytes)
    (ok : attempt sp (some t) d m pairs = (none,some z)) :
    let peers := pairs.take t.position ++ pairs.drop (t.position+1)
    peers.foldlM (register t) [] = some peers ∧
      assemble t.group.keys.length t.position t.pair peers = some pairs := by
  have response := congrArg Prod.snd ok
  change share sp t d m pairs = some z at response
  unfold share at response
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp response
  obtain ⟨_,slot,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,parsed,_⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨len,unique,valid⟩ := prepared _ _ _ _ r parsed
  have loc : pairs[t.position]? = some t.pair := by
    unfold guard at slot
    split at slot
    · assumption
    contradiction
  obtain ⟨hi,own⟩ := List.getElem?_eq_some_iff.mp loc
  let left := pairs.take t.position
  let right := pairs.drop (t.position+1)
  have split : left ++ t.pair :: right = pairs := by
    unfold left right
    rw [← own,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have order : pairs.Perm (t.pair :: (left ++ right)) :=
    split ▸ List.perm_middle
  have size := order.length_eq
  rw [List.length_cons] at size
  constructor
  · exact admit_peers t (left ++ right) (by omega) (order.nodup_iff.mp unique)
      (fun p h => valid p (order.mem_iff.mpr (List.mem_cons_of_mem _ h)))
  have nleft : left.length = t.position := by simp [left,Nat.min_eq_left hi.le]
  change assemble _ _ _ (left ++ right) = _
  rw [assemble,ite_eq_left (by omega)]
  rw [← nleft,List.take_left,List.drop_left]
  simpa using split

theorem registered_session (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (m pair localBytes : Bytes) (pairs shares : List Bytes)
    (signature : Bytes)
    (trace : sessionTrace sp g i sk fresh bound m pair localBytes pairs shares signature) :
    let peers := pairs.take i ++ pairs.drop (i+1)
    ∃ t, start sp g i (num sk) bound fresh = some t ∧ t.pair = pair ∧
      peers.foldlM (register t) [] = some peers ∧
      assemble g.keys.length i pair peers = some pairs ∧
      attempt sp (some t) (num sk) m pairs = (none,some localBytes) ∧
      combine sp g m pairs shares = some signature ∧ verify sp g.pk m signature = true := by
  obtain ⟨_,⟨t,init,own,signed⟩,_,_,final⟩ := session_exact _ _ _ _ _ _ _ _ _ _ _ _ trace
  have same : t.position = i ∧ t.group = g := by
    unfold start at init
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp init
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
    rw [← Option.some.inj out]
    exact ⟨rfl,rfl⟩
  have replay := registration _ _ _ _ _ _ signed
  rw [same.1,same.2,own] at replay
  exact ⟨t,init,own,replay.1,replay.2,signed,final⟩
```

</details>

<details>
<summary>Why do the two freshness probabilities differ?</summary>

In [MuSigScope.lean](../../../lean-vcv/MuSigScope.lean), both rules
inspect the same public history. Split ordered wins on whether the
aggregate rule also accepts. In the remaining branch, recover the
release on the other roster.

```lean
theorem ordered_split (sp : Profile) (nonce : NonceAlgorithm)
    (game : nonce = run ∨ nonce = fresh) (adv : Opponent sp) (steps : Nat) :
    advantage sp nonce .ordered adv steps = advantage sp nonce .aggregate adv steps +
      Pr{let v ← observe sp nonce adv steps}[v.wins .ordered ∧ v.cross] := by
  rw [advantage_eq_observe,advantage_eq_observe,
    prEvent_eq_prEvent_and_add_prEvent_and_not _ _ (fun v => v.wins .aggregate)]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply prEvent_congr_of_support
    intro v mem
    exact ⟨And.right,fun win => ⟨Target.Wins.ordered win (observe_authorized game mem),win⟩⟩
  · apply prEvent_congr_of_support
    intro v mem
    exact and_congr_right fun win => (Target.Wins.cross_iff win (observe_authorized game mem)).symm
```

</details>


<details>
<summary>How does wide reduction affect the replay bound?</summary>

[`wide_gap`](../../../lean-vcv/MuSigWide.lean) charges the first
run for replacing reduced challenges with uniform scalars.
`live_bound` then applies the replay bound to the uniform game.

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

</details>


### Proof of the byte experiment bound

<details>
<summary>Why does a nonce read consume zero challenge slots?</summary>

The router compares the framed domain, including the label and output
length. Both preprocessing labels and both message-bound labels differ
from the Schnorr challenge label for every payload.

```lean
theorem nonce_cost (tail : Nat) (id : String) (m : Option Bytes) (j : Slot) (parts : List Bytes) :
    (nonceDraw tail id m j parts).IsQueryBoundP (charge id tail) 0 := by
  have away := other_domain id (label m j) 66 parts
    (by cases m <;> cases j <;> simp only [label] <;> decide) (by decide)
    (.inl (by cases m <;> cases j <;> simp only [label] <;> decide))
  simp [nonceDraw,charge,SchnorrRoute.chargeRaw,onCell,away]
```

</details>

<details>
<summary>Follow the two accepted paths back to their session histories</summary>

The [byte adapter](../../../lean-vcv/MuSigRawFork.lean) gives the
uniform replay bound. Each path in that replay retains the byte
store and scalar table throughout the interaction. The final read
uses the scalar table left by the peer.

```lean
theorem raw_live_bound (nonce : NonceSource) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Peer sp tail σ) (steps q qOut : Nat) (budget : a.bounded q qOut) :
    let p := submit nonce sp d scope a steps
    let queries := steps*(q+1)+qOut
    let ε := Pr{let b ← game sp.id p}[b = true] - ↑(queries+1) * drawEpsilon
    ε * (ε / (queries + 1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let result ← replay (wrap (compile sp.id p)) queries}[success result ∧
        ∃ x y, result = some (x,y) ∧ historyOf nonce sp d scope a steps x ∧
          historyOf nonce sp d scope a steps y] := by
  intro p queries ε
  refine (byte_bound sp.id p queries (submit_cost _ _ _ _ _ _ _ _ budget)).trans
    (prEvent_mono_of_support _ _ _ ?_)
  rintro _ mem ⟨ok,x,y,rfl,_⟩
  let first := main (wrap (compile sp.id p))
  obtain ⟨path,i,loc,second,_,hx,_,_,hy,rfl,rfl⟩ :=
    contextFork_success first (nmaForkBudget queries) (.inr ()) (select queries) mem
  have good (path : PFunctor.FreeM.Path first)
      (sel : select queries (PFunctor.FreeM.output _ path) = some i) :
      historyOf nonce sp d scope a steps (PFunctor.FreeM.output _ path) := by
    apply recover _ _ _ _ _ _ _ _ (Fork.verified_of_forkPoint_eq_some Bytes sel)
    have reach := mem_support_replayFirstPath first path
    have image := Set.mem_image_of_mem (PFunctor.FreeM.output first) reach
    rw [← support_map,map_output_replayFirstPath] at image
    exact image
  exact ⟨ok,_,_,rfl,good path hx,good second.path hy⟩
```

</details>
