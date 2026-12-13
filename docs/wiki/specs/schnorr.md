# X-only Schnorr over P-521, draft 2

| Proposal | P521-Schnorr |
|---|---|
| Status | Experimental local draft, unnumbered |
| Type | Specification |
| Version | 2 |
| Required profile | [libp521/v2 with SHAKE256](expansion.md) |

## Abstract

This experimental variant of [BIP 340](https://bips.dev/340/) uses
[the shared encoding and expansion rules](expansion.md). A public key is
X(P). A signature $(r,s)$ consists of the nonce point's x coordinate
$r=x(R)$ and a response scalar $s$. Its encoding $X(R) \parallel S(s)$
occupies 132 bytes. Messages are arbitrary byte strings. Scalar
operations in the following equations are modulo $n$.

## Motivation

A verifier needs one byte-level rule for both single-party and aggregate
signatures. We retain the even-y convention and the equation $sG = R + eP$.
The curve, scalar width and transcript change together. The same message
bytes must reach both the nonce and challenge calculations.

## Algorithms

| [BIP 340](https://bips.dev/340/#specification) operation | Result in this draft | Lean |
|---|---|---|
| [`PubKey(sk)`](#public-key-generation) | 66-byte x-only key | `publicX` |
| [Public key conversion](#public-key-conversion) | The same key from a compressed point | `unpack`, then `be 66` on x |
| [`Sign(sk, m)`](#default-signing-algorithm) | 132-byte signature | `signChecked`, `schnorr` |
| [`Verify(pk, m, sig)`](#verification) | True or false | `equation`, `verify` |
| [`BatchVerify`](#randomized-batch-verification) | True, false or a sampling error | `coefficient`, `batch` |

A signer computes `pk = PubKey(sk)` and `sig = Sign(sk, m)`. A verifier
needs only `pk`, `m` and `sig`. The same `Verify` accepts the output of
[MuSig2 partial signature aggregation](musig2.md#partialsigagg).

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

### Public key generation

**`PubKey(sk)` → pk.** Take a 66-byte secret encoding sk. Reject an
incorrect length or an integer $d'$ outside $[1,n)$. Return the x coordinate of the point.
There are two secret representatives $d'$ and $n-d'$ for the same public key.
Both sign with the representative whose public point has even y.
A verifier recovers that point by lifting INT(pk) with even parity.
Use the conversion below if the input is a compressed key.

$$
d'=\mathrm{INT}(sk),\quad 1\le d'<n,\quad P'=d'G,\quad pk=X(P').
$$

```lean
def publicX (sk : Bytes) : Option Bytes := do
  guard (sk.size = 66 ∧ 0 < num sk ∧ num sk < n)
  return be 66 (base (num sk)).x
```

### Public key conversion

Given a 67-byte compressed key, validate it with `unpack` and return
the last 66 bytes. In the other direction, `lift_x(pk)` denotes the
even lift $\mathrm{lift}(pk,0)$. Re-encoding this point always gives
a 02 prefix. Keep the original prefix for [HD derivation](hd.md#ckdpub)
and [MuSig2 key aggregation](musig2.md#keyagg).

$$
\mathrm{bytes}(P)=X(P),\qquad
\mathrm{lift\_x}(X(P))=\begin{cases}
P&y(P)\text{ is even},\\
-P&y(P)\text{ is odd}.
\end{cases}
$$

In Lean the two directions are `be 66 point.x` after `unpack` and
`liftX pk 0`. In Go use [`SerializePubKey` and `ParsePubKey`](../../../schnorr/signature.go).

### Default signing algorithm

**`Sign(sk, m)` → sig.** The caller supplies a secret key and arbitrary
message bytes. The default algorithm also takes 32 auxiliary bytes
called `aux`. Lean makes that input explicit in
`signChecked`. Go uses 32 zero bytes when the caller omits it.
Reject invalid key or auxiliary lengths. Use the message bytes as
given, without a prehash or padding.

1. Compute `pk = PubKey(sk)`, retaining $d'$ and $P'$ from that
   calculation. For a finite point $A$, write $\epsilon(A)=1$ if
   $y(A)$ is even and $-1$ otherwise.
2. Normalize the secret. XOR its 66-byte encoding with the
   [auxiliary mask](#why-xor-the-auxiliary-mask), then derive the nonce.

$$
\begin{aligned}
d&=\epsilon(P')d'\bmod n,\quad P=dG,\\
t&=S(d)\oplus D(66,\text{schnorr/aux},aux),\\
k'&=H(\text{schnorr/nonce},t,pk,m).
\end{aligned}
$$

3. Reject $k'=0$. Normalize the nonce and compute the challenge and response.

$$
\begin{aligned}
R'&=k'G, & k&=\epsilon(R')k'\bmod n,\quad R=kG,\\
r&=x(R), & e&=H(\text{schnorr/challenge},X(R),pk,m),\\
s&=(k+ed)\bmod n, & \sigma&=X(R)\parallel S(s).
\end{aligned}
$$

4. Set `sig` to the bytes $\sigma$ above. Fail if `Verify(pk, m, sig)`
   returns false. Otherwise return `sig`.

```lean
def signed (d parity : Nat) := if parity % 2 = 0 then d else (n-d)%n

def response (k e d : Nat) := (k+e*d)%n

def schnorr (s : Profile) (d : Nat) (msg aux : Bytes) : Bytes :=
  let q := base d
  let pk := be 66 q.x
  let a := signed d q.y
  let mask := derive s 66 "schnorr/aux" [aux]
  let masked := (be 66 a).zipWith (· ^^^ ·) mask
  let k := hash s "schnorr/nonce" [masked,pk,msg]
  let r := base k
  let rx := be 66 r.x
  let e := hash s "schnorr/challenge" [rx,pk,msg]
  rx ++ be 66 (response (signed k r.y) e a)

def signChecked (s : Profile) (sk m aux : Bytes) : Option Bytes := do
  let pk ← publicX sk
  guard (aux.size = 32)
  let d := num sk
  let a := signed d (base d).y
  let masked := (be 66 a).zipWith (· ^^^ ·) (derive s 66 "schnorr/aux" [aux])
  guard (hash s "schnorr/nonce" [masked,pk,m] ≠ 0)
  let sig := schnorr s d m aux
  guard (verify s pk m sig)
  return sig
```

The auxiliary mask, nonce and challenge each consume 528 output bits.
Do not substitute the prefix of one longer squeeze for the auxiliary
mask. The purpose tags distinguish these equal-length requests.

The successful path is `schnorr`. The wrapper `signChecked` enforces
the rejection rules and calls `verify` below. It repeats the nonce
calculation to keep the original vector oracle independent.

### Verification

**`Verify(pk, m, sig)` → true or false.** Write $\sigma$ for `sig`.
Return false on any decoding failure. All offsets
start at zero. A signature is a raw concatenation with no DER wrapper,
recovery byte or hash-type suffix.

1. Require $|pk|=66$ and $|\sigma|=132$. Parse the two halves as
   unsigned integers. Reject $r\ge p$ or $s\ge n$.

$$
r=\mathrm{INT}(\sigma[0:66]),\qquad s=\mathrm{INT}(\sigma[66:132]).
$$

2. Compute `P = lift_x(pk)` and reconstruct the nonce point.
   Hash the original 66 bytes of $r$, including any leading zeros.

$$
\begin{aligned}
P&=\mathrm{lift}(pk,0),&e&=H(\text{schnorr/challenge},\sigma[0:66],pk,m),\\
R&=sG-eP.
\end{aligned}
$$

3. Accept exactly when $R\ne\mathcal O$, $y(R)$ is even and $x(R)=r$.
   The shared parser also lifts the first 66 bytes for the batch
   algorithm. A failed lift cannot satisfy the single-signature check.

```lean
structure Equation where
  key : J
  nonce : J
  response : Nat
  e : Nat

def equation (profile : Profile) (pk m sig : Bytes) : Option Equation := do
  guard (sig.size = 132)
  let key ← liftX pk 0
  let rx := sig.extract 0 66
  let nonce ← liftX rx 0
  let s := num (sig.extract 66 132)
  guard (s < n)
  return ⟨key,nonce,s,hash profile "schnorr/challenge" [rx,pk,m]⟩

def verify (s : Profile) (pk m sig : Bytes) : Bool :=
  match equation s pk m sig with
  | none => false
  | some t =>
    let q := plus [base t.response,times (n-t.e) t.key]
    q.z != 0 && q.y % 2 == 0 && q.x == t.nonce.x
```

A zero response is permitted. Test infinity before extracting affine
coordinates. Parsing a pair of in-range integers alone never establishes
signature validity. Verify does not require aux or the signing nonce.

### Why verification recovers the nonce

Let $P$ be the even lift of $pk$. After key normalization $dG=P$.
Likewise $kG$ has even y and x coordinate $r$. Since $G$ has order
$n$, reducing $s$ modulo $n$ preserves the point $sG$.

$$
sG-eP = kG+e(dG)-eP = kG.
$$

Rejecting odd y disambiguates the other lift of the same x coordinate.

**Response theorem.** For every normalized secret and nonce,

$$
((k+ed)\bmod n)G-e(dG)=kG.
$$

### Worked example

Use sk = S(3), aux = 31 zero bytes followed by 04 and the seven
message bytes `6c696270353231` (ASCII `libp521`). The public key is

    01a73d352443de29195dd91d6a64b5959479b52a6e5b123d9ab9e5ad7a112d7a
    8dd1ad3f164a3a4832051da6bd16b59fe21baeb490862c32ea05a5919d2ede37
    ad7d

Concatenate the following two 66-byte encodings to obtain the signature.
The leading zero byte of $r$ is part of the challenge input.

**Nonce coordinate $r$**

    006c6a320c7ad7f3da9eba10bea1853d212384344122c88dc7973bfb06a2c385
    10afe8e023f4daf505d8a324831393d9be696d61f06c00ab458932129ecf8feb
    e5d9

**Response scalar $s$**

    009b005ec937d6825b571c71d82e0744372e9ce427907ed09b0b95736e02fc14
    963f70e81d9387d279ebd8626b00439f62d03cf81eff3e8a6942bb41ef23482d
    c5be

Verification accepts this tuple and rejects it with the empty message.
Prepending a zero byte preserves the integer, but Verify rejects the
resulting 67-byte public key.

### Randomized batch verification

**`BatchVerify(pubkeys, messages, signatures)` → true, false or error.**
Pair the three lists by position. Require equal lengths. The
[Go API](../../../schnorr/batch.go) takes these triples as `BatchItem`
values and a separate randomness reader. Indices here start at zero.

1. Reject an empty batch. For a singleton, return `Verify(pk, m, sig)`
   without reading randomness.
2. For each item apply the length and range checks from `Verify`.
   Compute $P_i$ and $e_i$ as above. Set $R_i=\mathrm{lift}(\sigma_i[0:66],0)$.
   Reject the entire batch if either lift fails. The even lift enforces
   the parity that `Verify` checks on the reconstructed point.
3. Fix all the equations before sampling any weights.
   Set $a_0=1$. For each remaining item read exactly 66 fresh bytes
   $b_i$. Keep the low 521 bits and report an error for a short read
   or an out-of-range result. Do not resample.

$$
a_i=\mathrm{INT}(b_i)\bmod 2^{521},\qquad 1\le a_i<n.
$$

4. Accept if and only if the weighted equation holds.

$$
\left(\sum_i a_i s_i\bmod n\right)G
=\sum_i\left(a_i R_i+((a_i e_i)\bmod n)P_i\right).
$$

```lean
def coefficient (b : Bytes) : Option Nat := do
  guard (b.size = 66)
  let a := num b % 2^521
  guard (0 < a ∧ a < n)
  return a

def batch (s : Profile) (items : List (Bytes × Bytes × Bytes))
    (draws : List Bytes) : Option Bool := do
  if items.isEmpty then return false
  let some eqs := items.mapM (fun (k,m,sig) => equation s k m sig) | return false
  let weights ← (draws.take (eqs.length-1)).mapM coefficient
  guard (weights.length+1 = eqs.length)
  let pairs := (1 :: weights).zip eqs
  let lhs := base ((pairs.map fun (a,t) => a*t.response).sum % n)
  let rhs := plus (pairs.flatMap fun (a,t) => [times a t.nonce,times (a*t.e) t.key])
  return lhs.z == rhs.z && (lhs.z == 0 || (lhs.x == rhs.x && lhs.y == rhs.y))
```

Here `draws` models the reader as a list of byte strings.
`none` signals a sampling error. `some false` rejects the batch.
For a singleton the same equation with weight one consumes no bytes.

Use a cryptographic random source independent of the submitter.
A missing source or failed read is an error. Never substitute a fixed
coefficient. Masking gives a uniform 521-bit integer, and conditioning
on successful sampling gives a uniform nonzero scalar. This profile
draws directly from the verifier's source for each additional item.
[BIP 340](https://bips.dev/340/#batch-verification) describes expanding
a seed derived from the batch.

Write $E_i=s_iG-R_i-e_iP_i$. The test accepts when $\sum_i a_iE_i=\mathcal O$.
If exactly one residual is nonzero, the test always rejects. This
holds in any position because every accepted coefficient is nonzero
modulo $n$. The [single-failure theorem](../../../lean/BatchSingle.lean)
counts failures by position, including repeated inputs.

If two or more residuals are nonzero, fix every coefficient except
one with $i>0$ and $E_i\ne\mathcal O$.
Since Eᵢ has prime order n, at most one of the n − 1 possible values
can give O. For any fixed invalid batch, the chance of acceptance is
therefore at most 1/(n − 1) given successful independent uniform draws.

For $k$ sampled positions let $W=\{1,\ldots,n-1\}^k$.
Let $A$ contain exactly those assignments in $W$ that accept this
fixed invalid batch. The [counting proof](../../../lean/BatchBound.lean)
establishes

$$
(n-1)|A|\le |W|.
$$

Each $a$ in $1,\ldots,n-1$ has exactly 128 encodings. Their
big-endian integers are $h\cdot 2^{521}+a$ for $0\le h<128$.
For $k$ draws the [byte proof](../../../lean/BatchMask.lean) therefore
counts $128^k|A|$ accepting tuples among $128^k|W|$ tuples that pass
sampling. The reader must still supply independent uniform bytes
for the probability bound above. The [wire proof](../../../lean/WireCount.lean)
starts with the submitted triples. A malformed row rejects for every
draw sequence. Otherwise the bound applies to the tuples for which
the verifier returns a Boolean.

[Batch.lean](../../../lean/Batch.lean) proves the residual identity,
completeness and uniqueness of a cancelling coefficient. The probability
argument assumes the sampling conditions above. See the
[Go example and benchmarks](../implementation/batch.md).

**Batch theorems.** Every list of valid equations satisfies the
weighted check. If $E\ne\mathcal O$ and $W$ is fixed, there is at
most one canonical weight that cancels the residual.

$$
aE+W=bE+W=\mathcal O,\quad 0\le a,b<n\quad\Longrightarrow\quad a=b.
$$

## Rationale

If $P'$ has odd y, setting $d=n-d'$ preserves the x coordinate and
gives $P=dG$ even y. Apply the same rule to $k'$ and $R'$ to obtain
an even $R$. The challenge includes the public key so a change of key changes
the challenge transcript. It also commits to the exact message length
through the shared framing.

### Why XOR the auxiliary mask?

[BIP 340's default signer](https://bips.dev/340/#default-signing) also
uses XOR. As footnote 10 explains, hashing the auxiliary input under its
own tag guards against correlation with the secret. If a signer XORed
two identical strings directly, for instance, they would cancel.
Masking $S(d)$ before the nonce hash limits the operations in nonce
derivation that handle the unmasked secret.

Here $D$ expands 32 auxiliary bytes to match the 66 bytes of $S(d)$.
Only the signer computes $t$. The verifier checks the signature
equation independently of how the signer derived the nonce.

With 32 zero bytes the signer still runs $D$. That gives a fixed mask
and deterministic signing for a given key and message. Fresh,
unpredictable auxiliary bytes vary the mask across signatures.
Masking alone gives no guarantee against side channels.

### Which 66-byte strings get reduced?

D produces a 66-byte mask for the secret encoding. H produces a 66-byte
integer before reduction for both the nonce and challenge. A single
SHA512 digest would leave part of the scalar range unreachable. The mask
is never decoded as a scalar. The verifier checks $r$ against $p$ and $s$
against $n$, which differ even though both encodings occupy 66 bytes.

## Compatibility and security considerations

A BIP 340 signature is not valid input to this format. This proposal
specifies no Bitcoin script version, signature hash or activation rule.
Applications must agree on message construction. The Go signer defaults
to 32 zero auxiliary bytes and accepts a caller-supplied auxiliary value.
Never use that input as a raw nonce. A failed self-check releases no
signature. Separate nonce derivation across protocols. Reusing a nonce with a
different challenge compromises the key. Keep signing intermediates
private and avoid secret-dependent control flow and memory accesses.
The group equation alone gives no side-channel guarantee.

For a valid signing key and a fresh uniform 66-byte nonce draw, put
$M=256^{66}$ and $Q=\lfloor M/n\rfloor$. The probability of rejecting
a zero nonce is exactly $(Q+1)/M$ by
[`schnorr_reject`](../../../lean-vcv/FreshDraw.lean). Repeating the
same nonce query reuses its answer.

## Open questions

### Do we still want x-only keys and nonces?

[BIP 360](https://bips.dev/360/) proposes a P2MR output that commits
to a script tree. There is no output key or key-path spend. A public
key in a revealed leaf still costs witness bytes. Does saving one byte
there justify making every signer track which secret represents the
even lift, especially when HD derivation already uses full points?

| Candidate | Key bytes | Signature bytes | Sign adjustments |
|---|---:|---:|---|
| Current $X(P),X(R)$ | 66 | 132 | Secret and nonce |
| $C(P),X(R)$ | 67 | 132 | Nonce only |
| $C(P),C(R)$ | 67 | 133 | Neither |
| Pack parity into both encodings | 66 | 132 | Neither |

A 521-bit coordinate leaves seven unused bits in 66 bytes. Could a
new profile reserve one for parity and require the other six to be
zero? That would save the prefix byte at the cost of a new decoder.
Full points still require curve validation. The verifier would check
the specified parity instead of requiring an even lift.

Any change must bind the chosen key and nonce encodings in the
challenge. It also needs distinct profile separation, batch rules,
[MuSig2 transcripts](musig2.md#should-the-aggregate-preserve-parity)
and new vectors. The current profile rejects noncanonical coordinates.

### Other decisions

* Should deployments require fresh auxiliary randomness or retain the
  deterministic default for reproducible signing?
* Should public challenges use SHAKE256 even if secret nonce derivation
  moves to HKDF-SHA512? A mixed profile needs a new identifier, explicit
  Extract and Expand inputs, and matching MuSig2 vectors.
* Which application layer should supply a transaction digest and domain?

## Reference implementation and tests

[schnorr](../../../schnorr/signature.go) exposes signing and verification.
[normalize_key and schnorr_response](../../../lean/Group.lean) establish
the group identities. [lift_recovers](../../../lean/Coordinates.lean)
checks parity recovery for a valid point. These statements assume the
inputs to the equations. Replay the [vectors](vectors.md) and run
`go test -run TestOracle .` to check the public signature bytes.
The [adaptor draft](adaptor.md) completes pre-signatures into
signatures that this `Verify` accepts unchanged.

## Proofs

Each block comes from the linked Lean module. The first two blocks
connect the executable draft to the predicates shared with the
[Go proofs](../../../lean-goose/SchnorrResult.lean). The builds
check the two sides separately.

<details>
<summary>Verification agrees with the shared predicate</summary>

[DraftVerify.lean](../../../lean/DraftVerify.lean) covers every
fixed-width input. It uses [both directions of the lift proof](../../../lean/DraftLift.lean).

```lean
theorem verify_iff (sp : Profile) (pk m r s : Bytes)
    (width : pk.size = 66) (hr : r.size = 66) (hs : s.size = 66) :
    verify sp pk m (r ++ s) = true ↔ Triple.accepts sp pk m r s := by
  constructor
  · intro pass
    cases ok : equation sp pk m (r ++ s) with
    | none => rw [verify,ok] at pass; contradiction
    | some t =>
      obtain ⟨⟨key,a⟩,⟨nonce,b⟩,small⟩ := equation_inputs sp pk m r s hr hs t ok
      exact (prepared_iff sp pk m r s hr hs key nonce a b small).mp pass
  · intro pass
    obtain ⟨small,key,nonce⟩ := Batch.acceptance_requires_points _ _ _ _ _ pass
    obtain ⟨k,a⟩ := even_lift _ width key
    obtain ⟨q,b⟩ := even_lift _ hr nonce
    exact (prepared_iff sp pk m r s hr hs k q a b small).mpr pass
```

</details>

<details>
<summary>Signing returns the checked bytes or the same failure</summary>

[DraftVerify.lean](../../../lean/DraftVerify.lean)

```lean
theorem checked_exact (sp : Profile) (sk m aux : Bytes)
    (width : sk.size = 66) (size : aux.size = 32) :
    signChecked sp sk m aux = Triple.signingSpec sp (num sk) m aux := by
  unfold signChecked publicX Triple.signingSpec
  by_cases good : num sk < n ∧ num sk ≠ 0
  case neg =>
    have bad : ¬ (sk.size = 66 ∧ 0 < num sk ∧ num sk < n) := by omega
    simp only [guard,bad,good,ite_false]
    rfl
  have valid : 0 < num sk := Nat.pos_of_ne_zero good.2
  simp only [width,valid,good.1,size,true_and,guard_true,pure_bind,ite_eq_left good.2]
  let pk := be 66 (base (num sk)).x
  let a := signed (num sk) (base (num sk)).y
  let k := Triple.signNonce sp a pk m aux
  change (do
    guard (k ≠ 0)
    guard (verify sp pk m (schnorr sp (num sk) m aux))
    return schnorr sp (num sk) m aux) =
      if k = 0 then none else some (schnorr sp (num sk) m aux)
  by_cases zero : k = 0
  · simp only [guard,ne_eq,zero,not_true_eq_false,ite_false,ite_true]
    rfl
  obtain ⟨r,s,hr,hs,wire,pass⟩ := oracle_signature sp (num sk) m aux good.1 good.2 zero
  have test := (verify_iff sp pk m r s (by simp [pk,be]) hr hs).mpr pass
  rw [wire,test,ite_eq_right zero]
  simp only [zero,ne_eq,not_false_eq_true,guard_true,pure_bind]
  rfl

theorem trace_checked (sp : Profile) (sk m aux : Bytes) (out : Option Bytes)
    (width : sk.size = 66) (size : aux.size = 32)
    (trace : Triple.signTrace sp (num sk) m aux out) :
    out = signChecked sp sk m aux := by
  rw [checked_exact sp sk m aux width size]
  exact Triple.signTrace_exact _ _ _ _ _ trace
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
<summary>Secret and nonce normalization</summary>

[Group.lean](../../../lean/Group.lean)

```lean
theorem normalize_key (d y : Nat) (h : d < n) :
    signed d y • generator =
      if y % 2 = 0 then d • generator else -(d • generator) := by
  unfold signed
  split
  · rfl
  · rw [reduce_action generator generator_annihilated]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul, Nat.sub_add_cancel h.le, generator_annihilated]
```

</details>

<details>
<summary>Recovering the signing nonce</summary>

[Group.lean](../../../lean/Group.lean)

```lean
theorem schnorr_response (k e d : Nat) :
    response k e d • generator - e • (d • generator) = k • generator :=
  schnorr_equation generator generator_annihilated k e d
```

</details>

<details>
<summary>Batch residuals and completeness</summary>

[Batch.lean](../../../lean/Batch.lean)

```lean
theorem aggregate (xs : List Item) :
    ((xs.map left).sum%n) • generator - (xs.map right).sum =
      (xs.map (fun s => s.weight • residual s)).sum := by
  rw [reduce_action generator generator_annihilated]
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons,List.sum_cons,add_smul]
    rw [← weighted s, ← ih,add_sub_add_comm]
```

[Batch.lean](../../../lean/Batch.lean)

```lean
theorem complete (xs : List Item) (h : ∀ s ∈ xs, valid s) :
    ((xs.map left).sum%n) • generator = (xs.map right).sum := by
  rw [← sub_eq_zero,aggregate]
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.map_cons,List.sum_cons,ih (fun a ha => h a (by simp [ha]))]
    have hs := h s (by simp)
    simp [residual,show s.response • generator = _ from hs]
```

</details>

<details>
<summary>Agreement with individual checks for at most one failure</summary>

This theorem assumes successful preparation and sampling. The count
uses the draft's individual verifier on the original input bytes.

```lean
def passes (item : WireItem) := verify shake item.1 item.2.1 item.2.2

theorem single_failure {α : Type} (scalar : α → Nat) (point : α → Triple)
    (ts : List α) (ok : Bool) (items : List WireItem) (draws : List Bytes)
    (rows : List WeightedRow) (weights : List Nat)
    (trace : orderedDraws items draws rows weights)
    (check : weightedCheck scalar point ts rows ok)
    (few : (items.map passes).count false ≤ 1) :
    batch shake items draws = some ok ∧
      (ok = true ↔ (items.map passes).count false = 0) := by
  refine ⟨ordered_result _ _ _ _ _ _ _ _ trace check,?_⟩
  obtain ⟨inputs,ready,bounds⟩ := ordered_facts _ _ _ _ trace
  rw [weighted_exact scalar point ts rows ok ready check]
  exact count_failures _ _ inputs bounds few
```

</details>

<details>
<summary>Counting accepting assignments for a fixed invalid batch</summary>

`Draw` indexes the nonzero scalars starting at zero. Its successor
is the coefficient used in the equation. The first residual is
separate because its weight is always one.

```lean
abbrev Draw := Fin (n-1)

def cancels {k : Nat} (first : curve.Point) (errors : Fin k → curve.Point)
    (weights : Fin k → Draw) :=
  first + ∑ i, (weights i).val.succ • errors i = 0

theorem cancellation_bound {k : Nat} (first : curve.Point) (errors : Fin k → curve.Point)
    (invalid : first ≠ 0 ∨ ∃ i, errors i ≠ 0) :
    Nat.card {w : Fin k → Draw // cancels first errors w} * (n-1) ≤
      Nat.card (Fin k → Draw) := by
  classical
  by_cases later : ∃ i, errors i ≠ 0
  · obtain ⟨i,bad⟩ := later
    let A := {w : Fin k → Draw // cancels first errors w}
    let put := fun p : A × Draw => Function.update p.1.val i p.2
    have inj : Function.Injective put := by
      rintro ⟨a,x⟩ ⟨b,y⟩ eq
      change Function.update a.val i x = Function.update b.val i y at eq
      apply Prod.ext
      · apply Subtype.ext
        apply restore first errors i bad _ _ a.property b.property
        intro j ne
        simpa only [Function.update_of_ne ne] using congrFun eq j
      · simpa only [Function.update_self] using congrFun eq i
    have count := Nat.card_le_card_of_injective put inj
    rw [Nat.card_prod,Nat.card_fin] at count
    exact count
  have bad := invalid.resolve_right later
  push Not at later
  have empty : IsEmpty {w : Fin k → Draw // cancels first errors w} := by
    refine ⟨fun w => bad ?_⟩
    simpa [cancels,later] using w.property
  simp

theorem ordered_bound {α : Type} (scalar : α → Nat) (point : α → Triple)
    (ts : List α) (ok : Bool) (items : List WireItem) (draws : List Bytes)
    (head : WeightedRow) (tail : List WeightedRow) (weights : List Nat)
    (trace : orderedDraws items draws (head :: tail) weights)
    (check : weightedCheck scalar point ts (head :: tail) ok)
    (bad : ∃ item ∈ items, passes item = false) :
    let first := residual (interpret head)
    let rows := tail.map interpret
    let errors := fun i => residual (rows.get i)
    (∃ w : Fin rows.length → Draw,
      (∀ i, (rows.get i).weight = (w i).val.succ) ∧
      (ok = true ↔ cancels first errors w)) ∧
    Nat.card {w : Fin rows.length → Draw // cancels first errors w} * (n-1) ≤
      Nat.card (Fin rows.length → Draw) := by
  intro first rows errors
  obtain ⟨inputs,ready,bounds⟩ := ordered_facts _ _ _ _ trace
  constructor
  · have legal (i : Fin rows.length) :
        0 < (rows.get i).weight ∧ (rows.get i).weight < n := by
      obtain ⟨row,mem,eq⟩ := List.mem_map.mp (show rows.get i ∈ tail.map interpret from
        List.get_mem rows i)
      rw [← eq]
      exact bounds row (List.mem_cons_of_mem _ mem)
    let w : Fin rows.length → Draw := fun i =>
      ⟨(rows.get i).weight - 1,by have := legal i; omega⟩
    have order (i) : (rows.get i).weight = (w i).val.succ := by
      exact (Nat.succ_pred_eq_of_pos (legal i).1).symm
    have unit : (interpret head).weight = 1 :=
      (List.cons.inj trace.2.2.2.2.1).1.symm
    refine ⟨w,order,?_⟩
    rw [weighted_exact scalar point ts _ _ ready check]
    exact (cancels_iff _ rows w unit order).symm
  apply cancellation_bound
  obtain ⟨row,mem,nz⟩ := failed_row items _ inputs bad
  rcases List.mem_cons.mp mem with rfl | later
  · exact Or.inl nz
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp later
  exact Or.inr ⟨i,by unfold errors; rw [eq]; exact nz⟩
```

</details>

<details>
<summary>From masked bytes to the bound on successful draws</summary>

Each successful draw has a unique decomposition into its upper
seven bits and its coefficient. The proof counts ordered tuples,
including repeated coefficients.

```lean
theorem sample_iff (w : Draw) (b : Bytes) :
    coefficient b = some w.val.succ ↔ b.size = 66 ∧ num b % 2^521 = w.val.succ := by
  have limit : w.val.succ < n := by have := w.isLt; omega
  constructor
  · intro h
    unfold coefficient at h
    obtain ⟨_,size,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
    refine ⟨?_,Option.some.inj out⟩
    unfold guard at size
    split at size
    · assumption
    contradiction
  rintro ⟨width,low⟩
  simp only [coefficient,width,low,limit,Nat.succ_pos,and_self,guard_true,pure_bind]
  rfl

theorem sample_count (w : Draw) :
    Nat.card {b : Bytes // coefficient b = some w.val.succ} = 128 := by
  rw [← Nat.card_congr (sampleEquiv w),Nat.card_fin]

theorem assignment_count {k : Nat} (w : Fin k → Draw) :
    Nat.card {b : Fin k → Bytes // ∀ i, coefficient (b i) = some (w i).val.succ} = 128^k := by
  rw [← Nat.card_congr (assignmentEquiv w),Nat.card_fun,Nat.card_fin,Nat.card_fin]

def samples {k : Nat} (allow : (Fin k → Draw) → Prop) (b : Fin k → Bytes) :=
  ∃ w, allow w ∧ ∀ i, coefficient (b i) = some (w i).val.succ

theorem byte_bound {k : Nat} (first : curve.Point) (errors : Fin k → curve.Point)
    (invalid : first ≠ 0 ∨ ∃ i, errors i ≠ 0) :
    Nat.card {b // samples (cancels first errors) b} * (n-1) ≤
      Nat.card {b // samples (fun _ : Fin k → Draw => True) b} := by
  rw [samples_count,samples_count,mul_right_comm]
  have all : Nat.card {w : Fin k → Draw // True} = Nat.card (Fin k → Draw) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))
  rw [all]
  exact Nat.mul_le_mul_right _ (cancellation_bound first errors invalid)
```

</details>

<details>
<summary>Uniqueness of the cancelling weight</summary>

[Batch.lean](../../../lean/Batch.lean)

```lean
theorem unique_weight (e rest : curve.Point) (he : e ≠ 0)
    {a b : Nat} (ha : a < n) (hb : b < n)
    (ea : a • e + rest = 0) (eb : b • e + rest = 0) : a = b := by
  let _ : Fact n.Prime := ⟨prime_n⟩
  have order : addOrderOf e = n := addOrderOf_eq_prime (all_killed e) he
  have aux (u v : Nat) (hu : u < n) (huv : u • e = v • e) : u ≤ v := by
    by_contra! h
    have hz : (u-v) • e = 0 := by
      apply add_right_cancel (b := v • e)
      rw [← add_smul,Nat.sub_add_cancel h.le,zero_add,huv]
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rw [order] at hd
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le _ _) hu) hd
  have eq := add_right_cancel (ea.trans eb.symm)
  exact Nat.le_antisymm (aux a b ha eq) (aux b a hb eq.symm)
```

</details>

The [batch case proofs](../../../lean/BatchCases.lean) distinguish
rejection from a sampling error. An empty batch or any malformed
equation gives `some false`. A fixed-width singleton agrees with `verify` for
every draw list. Once all equations parse, a nonempty batch returns
`none` exactly when the required prefix is short or contains a
rejected draw. Extra draws have no effect.

<details>
<summary>Lean proofs for empty, malformed, singleton and failed sampling cases</summary>

```lean
private theorem failed {α β : Type} (f : α → Option β) (xs : List α)
    (x : α) (mem : x ∈ xs) (bad : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · rw [bad]
      rfl
    · rw [ih later]
      cases f y <;> rfl

theorem empty_batch (sp : Profile) (draws : List Bytes) :
    batch sp [] draws = some false := by
  rfl

theorem malformed (sp : Profile) (items : List WireItem) (draws : List Bytes)
    (pk m sig : Bytes) (mem : (pk,m,sig) ∈ items) (bad : equation sp pk m sig = none) :
    batch sp items draws = some false := by
  have h := failed (fun (k,m,sig) => equation sp k m sig) items _ mem bad
  unfold batch
  rw [h]
  split <;> rfl

-- Go verifies one signature directly. The draft assigns weight one
-- and consumes no draws, even if the caller supplied extra bytes.
theorem singleton (sp : Profile) (pk m r s : Bytes) (draws : List Bytes)
    (width : pk.size = 66) (hr : r.size = 66) (hs : s.size = 66) :
    batch sp [(pk,m,r ++ s)] draws = some (verify sp pk m (r ++ s)) := by
  have eq := draft_prepare sp pk m r s width hr hs
  cases h : prepare sp pk m r s with
  | none =>
    rw [h] at eq
    rw [malformed sp _ draws pk m _ (by simp) eq,verify,eq]
    rfl
  | some row =>
    rw [h] at eq
    have parsed : [(pk,m,r ++ s)].mapM (fun (k,m,sig) => equation sp k m sig) =
        some ([(row,1)].map (draftRow ∘ Prod.fst)) := by
      rw [List.mapM_cons]
      simp only [eq]
      rfl
    rw [batch_result sp _ draws [] [(row,1)] rfl parsed (by simp) rfl]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [verify_iff _ _ _ _ _ width hr hs,(prepared_valid _ _ _ _ _ hr row 1 h).2]
    simp [interpret,residual,valid,sub_eq_zero]

private theorem map_size {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (ok : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [← ok]
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    cases h : f x with
    | none => simp [h] at ok
    | some y =>
      cases g : xs.mapM f with
      | none => simp [h,g] at ok
      | some zs =>
        simp [h,g] at ok
        rw [← ok,List.length_cons,List.length_cons,ih _ g]

-- Only the required prefix matters. A short prefix or a rejected
-- coefficient has no batch result, unlike a malformed signature.
theorem draw_failure (sp : Profile) (items : List WireItem) (draws : List Bytes)
    (eqs : List Equation) (live : items.isEmpty = false)
    (parsed : items.mapM (fun (k,m,sig) => equation sp k m sig) = some eqs) :
    batch sp items draws = none ↔ draws.length + 1 < items.length ∨
      ∃ d ∈ draws.take (items.length-1), coefficient d = none := by
  have len := map_size _ _ _ parsed
  have positive : 0 < items.length := by cases items <;> simp_all
  unfold batch
  simp only [live,Bool.false_eq_true,ite_false,parsed,len,Option.bind_eq_bind]
  cases h : (draws.take (items.length-1)).mapM coefficient with
  | none =>
    have witness (ds : List Bytes) (bad : ds.mapM coefficient = none) :
        ∃ d ∈ ds, coefficient d = none := by
      induction ds with
      | nil => contradiction
      | cons d ds ih =>
        rw [List.mapM_cons] at bad
        cases c : coefficient d with
        | none => exact ⟨d,by simp,c⟩
        | some a =>
          cases rest : ds.mapM coefficient with
          | some ws => simp [c,rest] at bad
          | none =>
            obtain ⟨x,hx,b⟩ := ih rest
            exact ⟨x,by simp [hx],b⟩
    exact ⟨fun _ => Or.inr (witness _ h),fun _ => rfl⟩
  | some ws =>
    have count := map_size _ _ _ h
    rw [List.length_take] at count
    have good : ¬ ∃ d ∈ draws.take (items.length-1), coefficient d = none := by
      rintro ⟨d,mem,bad⟩
      rw [failed coefficient _ _ mem bad] at h
      contradiction
    simp only [good,or_false,Option.bind_some,guard]
    split
    · simp
      omega
    · simp
      omega
```

</details>

<details>
<summary>Comparing the draft and projective batch equations</summary>

[DraftBatch.lean](../../../lean/DraftBatch.lean) requires the same
rows in the same order and successful sampling of matching weights.
The result concerns those weights. Randomness quality remains a
separate assumption.

```lean
theorem parsed_rows (items : List (Bytes × Bytes × Bytes)) (rows : List WeightedRow)
    (inputs : List.Forall₂ (inputRow shake) items rows) :
    items.mapM (fun (k,m,sig) => equation shake k m sig) =
      some (rows.map (draftRow ∘ Prod.fst)) := by
    induction inputs with
    | nil => rfl
    | @cons item row items rows one _ ih =>
      obtain ⟨r,s,wire,w,hr,hs,prepared⟩ := one
      rcases item with ⟨pk,m,sig⟩
      dsimp only at wire w prepared
      subst sig
      rw [List.mapM_cons,ih]
      simp only [draft_prepare shake pk m r s w hr hs,prepared]
      rfl

theorem batch_agrees {α : Type} (scalar : α → Nat) (point : α → Triple)
    (ts : List α) (ok : Bool) (items : List (Bytes × Bytes × Bytes))
    (draws : List Bytes) (weights : List Nat) (rows : List WeightedRow)
    (inputs : List.Forall₂ (inputRow shake) items rows)
    (sampled : (draws.take (rows.length-1)).mapM coefficient = some weights)
    (order : 1 :: weights = rows.map Prod.snd)
    (bounds : ∀ r ∈ rows, r.2 < n)
    (check : weightedCheck scalar point ts rows ok) :
    batch shake items draws = some ok := by
  have ready : ∀ row ∈ rows, row.2 < n ∧
      ∃ pk m r s, prepare shake pk m r s = some row.1 ∧ r.size = 66 := by
    intro row hr
    have present : ∃ item, inputRow shake item row := by
      clear check bounds order sampled
      induction inputs with
      | nil => contradiction
      | cons one _ ih =>
        rcases List.mem_cons.mp hr with rfl | tail
        · exact ⟨_,one⟩
        exact ih tail
    obtain ⟨item,h⟩ := present
    obtain ⟨r,s,_,_,width,_,eq⟩ := h
    exact ⟨bounds _ hr,_,_,r,s,eq,width⟩
  have accepted := prepared_batch_exact scalar point ts rows ok check ready
  have nonempty : items.isEmpty = false := by
    have len := inputs.length_eq
    have count := congrArg List.length order
    simp only [List.length_map,List.length_cons] at count
    cases items <;> simp_all only [List.length_nil,List.isEmpty_cons]
    omega
  have parsed := parsed_rows items rows inputs
  rw [batch_result shake items draws weights rows nonempty parsed sampled order]
  congr 1
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,accepted])
```

</details>

<details>
<summary>Counting Boolean results from the executable verifier</summary>

The [proof](../../../lean/DraftCount.lean) fixes the parsed equations
before drawing coefficients. It counts each ordered tuple of bytes
once, even when several positions hold identical signatures.

```lean
theorem draft_bound {k : Nat} (items : List WireItem) (head : WeightedRow)
    (tail : Fin k → WeightedRow)
    (inputs : List.Forall₂ (inputRow shake) items (head :: List.ofFn tail))
    (bad : ∃ item ∈ items, passes item = false) :
    let total := Nat.card {b : Fin k → Bytes // (batch shake items (List.ofFn b)).isSome = true}
    let accepted := Nat.card {b : Fin k → Bytes // batch shake items (List.ofFn b) = some true}
    total = (n-1)^k * 128^k ∧ accepted * (n-1) ≤ total := by
  have count : items.length = k+1 := by simpa using inputs.length_eq
  have spec := samples_iff items head tail count (parsed_rows _ _ inputs)
  have invalid : residual (interpret head) ≠ 0 ∨ ∃ i, residual (interpret (tail i)) ≠ 0 := by
    obtain ⟨row,mem,nz⟩ := failed_row items _ inputs bad
    rw [List.map_cons,List.map_ofFn] at mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Or.inl nz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp rest
    exact Or.inr ⟨i,nz⟩
  dsimp only
  simp only [fun b => (spec b).1, fun b => (spec b).2]
  refine ⟨?_,byte_bound _ _ invalid⟩
  have all : Nat.card {w : Fin k → Draw // True} = Nat.card (Fin k → Draw) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))
  rw [samples_count,all,Nat.card_fun,Nat.card_fin,Nat.card_fin]
```

</details>

<details>
<summary>From submitted triples to the counting bound and single-failure result</summary>

```lean
theorem wire_bound (items : List WireItem) (k : Nat) (count : items.length = k+1)
    (bad : ∃ item ∈ items, passes item = false) :
    (∀ draws, batch shake items draws = some false) ∨
    (let total := Nat.card {b : Fin k → Bytes // (batch shake items (List.ofFn b)).isSome = true}
     let accepted := Nat.card {b : Fin k → Bytes // batch shake items (List.ofFn b) = some true}
     total = (n-1)^k * 128^k ∧ accepted * (n-1) ≤ total) := by
  by_cases ok : ∀ x ∈ items, equation shake x.1 x.2.1 x.2.2 ≠ none
  · obtain ⟨rows,inputs⟩ := rows_exist _ ok
    have len := inputs.length_eq.symm.trans count
    cases rows with
    | nil => simp at len
    | cons head tail =>
      have eq : tail.length = k := Nat.succ.inj len
      subst k
      right
      apply draft_bound items head tail.get _ bad
      rw [List.ofFn_get]
      exact inputs
  push Not at ok
  obtain ⟨⟨pk,m,sig⟩,mem,failed⟩ := ok
  exact Or.inl fun draws => malformed shake items draws pk m sig mem failed

theorem trace_single {α : Type} (scalar : α → Nat) (point : α → Triple)
    (items : List WireItem) (draws : List Bytes) (ok : Bool)
    (trace : manyTrace scalar point items draws (some ok))
    (few : (items.map passes).count false ≤ 1) :
    batch shake items draws = some ok ∧
      (ok = true ↔ (items.map passes).count false = 0) := by
  refine ⟨many_exact _ _ _ _ _ trace,?_⟩
  rcases trace with ⟨eq,_,item,mem,r,s,bytes,w,hr,hs,parse⟩ | ⟨eq,_⟩ |
    ⟨rows,weights,ts,res,ordered,check,eq⟩
  · have failed : passes item = false := by
      rw [passes,bytes,verify,draft_prepare _ _ _ _ _ w hr hs]
      cases h : prepare shake item.1 item.2.1 r s with
      | none => rfl
      | some row => simp [h] at parse
    have present : false ∈ items.map passes := List.mem_map.mpr ⟨item,mem,failed⟩
    simp [Option.some.inj eq,List.count_eq_zero,present]
  · contradiction
  rw [Option.some.inj eq]
  exact (single_failure scalar point ts res items draws rows weights ordered check few).2
```

</details>
