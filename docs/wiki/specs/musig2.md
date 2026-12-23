# Two-round MuSig2 over P-521

> This page records draft 6. See [Waystone signing](waystone.md) for
> the Go implementation on this branch and the remaining proof obligations.

**P521-MuSig2 · Draft 6 · Experimental, unnumbered.** This adapts
[BIP 327](https://bips.dev/327/) for the `libp521/v6` profile.
The [original draft](musig2-v1.md) uses a different transcript.
The profiles are incompatible, even when two values have the same length.

## Abstract

A roster of distinct signers produces one ordinary [Schnorr
signature](schnorr.md) under the final aggregate key. Signers may
publish both nonce points before learning the roster or the message.
The Go session API signs a 32-byte message.

## Specification

### Curve and byte strings

Use [secp521r1](../curves/secp521r1.md). Write $G$ for the generator,
$n$ for its order and $p=2^{521}-1$ for the field prime. All integers
are big-endian. $S(d)$ encodes a scalar below $n$ in exactly 66 bytes.
Reject a secret of zero. Never reduce an out-of-range wire value.

For a finite point $P=(x,y)$, define

$$
C(P) = \mathrm{BE}_{66}(x + 2^{527}(y\bmod 2)).
$$

The first byte is one of `00`, `01`, `80` or `81`. Bit 7 is the
parity of $y$, bits 6 through 1 are zero and bit 0 is the high bit of
$x$. Decode exactly 66 bytes. Clear only the parity bit, reject
$x \ge 2^{521}-1$, then recover the square root with that parity.
Reject a missing root. Infinity has no encoding. All-zero bytes are a
valid finite point. A scalar $S(d)$ is still a 66-byte big-endian
integer below $n$ with all seven spare bits clear.
The six reserved bits refer to a standalone point. Two points with the
same x coordinate and opposite signs have different encodings.

```lean
def pack (q : J) : Bytes := be 66 (q.x + q.y%2 * 2^527)

def liftX (raw : Bytes) (parity : Nat) : Option J := do
  let x := num raw
  guard (raw.size = 66 ∧ x < p)
  let u := sub (x^3 + coeffB) (3*x)
  let r := (List.range 519).foldl (fun y _ => y*y%p) u
  let y := if r%2 = parity then r else sub 0 r
  guard (y*y%p = u ∧ y%2 = parity)
  return ⟨x,y,1⟩

def unpack (bs : Bytes) : Option J :=
  if bs.size = 66 then liftX (be 66 (num bs % 2^527)) (num bs / 2^527)
  else none
```

### Expanding the hash output

Use SHAKE256. For a byte string $x$, let $F(x)$ be its eight-byte length
followed by $x$. Encode the tag as ASCII. Feed the following bytes to
SHAKE256 and read exactly $L$ bytes to obtain $D(L,tag,x_1,\ldots,x_m)$.

```text
F("libp521/v6") || F("SHAKE256") || F(tag) || U64(L) || F(x1) || ... || F(xm)
```

For a full-width scalar, $H$ clears the high seven bits of the first
byte (`buf[0] &= 1`). Use the remaining 521 bits as a big-endian
integer in scalar arithmetic. In equations,

$$
H(tag,\ldots)=(\mathrm{int}(D(66,tag,\ldots))\bmod 2^{521})\bmod n.
$$

Since $2^{521}<2n$, at most one subtraction of $n$ is needed.
Never retry the draw. The output length is part of the hash input.
[Expansion and encodings](expansion.md) explains the choice of lengths.

```lean
def frame (a : Bytes) := be 8 a.size ++ a

def derive (s : Profile) (size : Nat) (label : String) (parts : List Bytes) : Bytes :=
  let header := frame (text "libp521/v6") ++ frame (text s.id) ++ frame (text label) ++ be 8 size
  s.expand (parts.foldl (fun acc a => acc ++ frame a) header) size

def hash (s : Profile) (label : String) (parts : List Bytes) :=
  num (derive s 66 label parts) % 2^521 % n
```

### IndividualPubkey and KeySort

Each participant supplies $C(P_i)$ where $P_i=d_iG$. Agree on the
roster and its order before signing. If sorting, compare all 66 bytes
lexicographically, including parity. Use that same order for the public
nonce pairs and shares.

```lean
def ordered (keys : List Bytes) (sort : Bool) :=
  if sort then keys.mergeSort (fun a b => decide (a.toList ≤ b.toList)) else keys
```

### KeyAgg

**KeySort and KeyAgg** optionally sort packed encodings lexicographically.
Require at least two distinct participants and reject duplicates.
Hash the concatenated roster as one field with $D(64,\text{musig/list},\ldots)$
to get $L$. The second weight is one. For every other participant use
$a_i=H(\text{musig/weight},L,C(P_i))$ and reject zero. Keep the full
$Q_0=\sum_i a_iP_i$ and reject infinity.

```lean
def roster (s : Profile) (keys : List Bytes) : Option Roster := do
  guard (2 ≤ keys.length ∧ keys.eraseDups = keys)
  let points ← keys.mapM unpack
  let l := derive s 64 "musig/list" [keys.foldl (· ++ ·) #[]]
  let weights := keys.zipIdx.map fun (key,i) =>
    if i = 1 then 1 else hash s "musig/weight" [l,key]
  guard (!weights.contains 0)
  let q := plus (List.zipWith times weights points)
  guard (q.z ≠ 0)
  return ⟨keys,weights,l,pack q⟩
```

### ApplyTweak

Suppose Alice and Bob want to sign under $Q_0+tG$. Both include the
same ordered offsets in `WithTweaks(t1, t2, ...)` when calling
`NewContext`. Multiple options append in order. Each offset is a
canonical 66-byte big-endian scalar. Zero is valid. Reject a value at
least $n$ instead of reducing the supplied bytes.

**ApplyTweak** starts with $T_0=0$. For each offset $t_j$ compute

$$
Q_j=Q_{j-1}+t_jG,\qquad T_j=(T_{j-1}+t_j)\bmod n.
$$

Reject infinity at *any* step, even if a later offset would restore a
finite point. Call the final values $Q,T$. With no tweaks these are
$Q_0,0$. `CombinedKey` returns $Q$. Keep each resulting point's actual parity.
The original keys, $L$ and the individual weights stay fixed. This is
the plain additive mode of [BIP 327](https://bips.dev/327/#key-tweaking).
There is no x-only tweak mode or automatic Taproot hash here.

```lean
def applyTweaks (g : Roster) (offsets : List Bytes) : Option (Roster × Nat) := do
  let mut q ← unpack g.pk
  let mut t := 0
  for raw in offsets do
    let a := num raw
    guard (raw.size = 66 ∧ a < n)
    q := plus [q,base a]
    guard (q.z ≠ 0)
    t := (t+a)%n
  return ({g with pk := pack q},t)
```

### NonceGen

Draw 32 fresh random bytes per signer and session. Never reuse a seed.
Reject either zero nonce scalar. With a known roster the inputs are
as follows.

**NonceGen** uses 32 fresh random bytes, $S(d_i)$, $C(P_i)$, $L$ and
$C(Q)$, in order. When the 32-byte message is known, append it and
use $H$ with `musig/nonce1` and `musig/nonce2`. Otherwise omit the
message and use `musig/pre/nonce1` and `musig/pre/nonce2`.

```lean
def start (s : Profile) (g : Roster) (i d : Nat) (m : Option Bytes) (fresh : Bytes) :
    Option Secrets := do
  guard (0 < d ∧ d < n ∧ fresh.size = 32)
  let key ← g.keys[i]?
  guard (pack (base d) = key)
  let fields := [fresh,be 66 d,key,g.digest,g.pk]
  let nonce := fun j => match m with
    | some msg => hash s ("musig/nonce" ++ j) (fields ++ [msg])
    | none => hash s ("musig/pre/nonce" ++ j) fields
  let a := nonce "1"
  let b := nonce "2"
  guard (a ≠ 0 ∧ b ≠ 0)
  return ⟨a,b,pack (base a) ++ pack (base b),m,g,i⟩
```

### Reserving before the roster is known

Alice can also call `GenNonces(key, rand)` and send `pair.PublicNonce()`
before she knows Bob's key, the tweak or the message. Draw 32 fresh,
unpredictable bytes $f$ for every reservation. Use two separate labels.

```text
u_i = H("musig/early/nonce1", f, S(d_i), C(P_i))
v_i = H("musig/early/nonce2", f, S(d_i), C(P_i))
```

When Alice knows the full roster and tweaks, she checks the resulting
aggregate key and calls `ctx.NewSession(musig2.WithPreGeneratedNonce(pair))`.
Supply exactly one reservation or a nonce reader. Conflicting sources
fail before the claim. A claim consumes the handle before checking the
signer's slot. A wrong-key claim therefore burns it. Copies share the
same flag. A reserved pair can be used with `WithMessage(m)` to require
that message at signing. Its nonce derivation has already happened.
Without that option the first `Sign(m)` fixes the message.

One signer may reserve early while another uses a known roster.
Neither the mode nor the tweak list is transmitted in a nonce pair.
Signers must authenticate the roster and agree on the intended key.
Only the final aggregate key enters binding and challenge computation.
Discard abandoned reservations. The in-memory guard does not protect
against restoring a snapshot or repeating the random stream.

```lean
def earlyLabel (second : Bool) :=
  if second then "musig/early/nonce2" else "musig/early/nonce1"

def reserve (s : Profile) (d : Nat) (seed : Bytes) : Option Reservation := do
  guard (0 < d ∧ d < n ∧ seed.size = 32)
  let pk := pack (base d)
  let fields := [seed,be 66 d,pk]
  let a := hash s (earlyLabel false) fields
  let b := hash s (earlyLabel true) fields
  guard (a ≠ 0 ∧ b ≠ 0)
  return ⟨pk,a,b⟩

def claim (pending : Option Reservation) (g : Roster) (i : Nat) (m : Option Bytes) :
    Option Reservation × Option Secrets :=
  (none, do
    let r ← pending
    guard (g.keys[i]? = some r.pk)
    let pair := pack (base r.first) ++ pack (base r.second)
    return ⟨r.first,r.second,pair,m,g,i⟩)
```

### Registration and failure

In every mode reject either zero nonce scalar. Publish
$C(U_i)\Vert C(V_i)$ for $U_i=u_iG$ and $V_i=v_iG$.
Register one pair per signer in roster order, skipping the local signer.
Reject duplicate pairs, checking only occupied roster slots. Two
all-zero encodings form a valid pair. Consume the local pair on the first
signing attempt, including failure.

```lean
def register (state : Secrets) (peers : List Bytes) (pair : Bytes) :
    Option (List Bytes) := do
  guard (peers.length + 1 < state.group.keys.length)
  guard (pair.size = 132 ∧ pair ≠ state.pair ∧ pair ∉ peers)
  let _ ← unpack (pair.extract 0 66)
  let _ ← unpack (pair.extract 66 132)
  return peers ++ [pair]

def assemble (count i : Nat) (own : Bytes) (peers : List Bytes) :
    Option (List Bytes) :=
  if i < count ∧ peers.length + 1 = count then
    some (peers.take i ++ [own] ++ peers.drop i)
  else none

def attempt (s : Profile) (state : Option Secrets) (d : Nat)
    (m : Bytes) (pairs : List Bytes) : Option Secrets × Option Bytes :=
  (none, state.bind fun t => share s t d m pairs)
```

### NonceAgg

Decode both points from each pair in roster order. Check each pair
is exactly 132 bytes and reject duplicates. Sum the two columns
separately. Reject infinity in either column.

$$
U=\sum_i U_i,\qquad V=\sum_i V_i.
$$

### GetSessionValues

Bind the message before computing

$$
b=H(\text{musig/binding},C(U),C(V),C(Q),m),\quad R=U+bV.
$$

Reject infinity for $U,V,R$. Use the Schnorr challenge with $Q$ as
the public key. The [short challenge](../verification/musig-short.md) only affects $e$.
The weights $a_i$, binding factor $b$ and nonces remain full-width.
So does the product $ea_i \bmod n$ in a partial verification.

$$
e=\mathrm{int}(D(32,\text{schnorr/challenge},C(R),C(Q),m)).
$$

```lean
def shortChallenge (s : Profile) (parts : List Bytes) :=
  num (derive s 32 "schnorr/challenge" parts) % (2^256)

def prepare (s : Profile) (g : Roster) (m : Bytes) (raw : List Bytes) :
    Option Round := do
  guard (raw.length = g.keys.length ∧ raw.eraseDups = raw)
  let pairs ← raw.mapM fun pair => do
    guard (pair.size = 132)
    return (← unpack (pair.extract 0 66), ← unpack (pair.extract 66 132))
  let u := plus (pairs.map Prod.fst)
  let v := plus (pairs.map Prod.snd)
  guard (u.z ≠ 0 ∧ v.z ≠ 0)
  let b := hash s "musig/binding" [pack u,pack v,g.pk,m]
  let t := plus [u,times b v]
  guard (t.z ≠ 0)
  let e := shortChallenge s [pack t,g.pk,m]
  return ⟨pairs,b,t,e⟩
```

### Sign

Require the registered pair at the signer's position to match its own
pair. Enforce the message binding if present. Compute the response
using both private nonces and the original secret, then check the
share before release.

$$
s_i=(u_i+bv_i+ea_id_i)\bmod n.
$$

```lean
def share (s : Profile) (state : Secrets) (d : Nat) (m : Bytes)
    (raw : List Bytes) : Option Bytes := do
  let i := state.position
  let g := state.group
  guard (state.message = none ∨ state.message = some m)
  guard (raw[i]? = some state.pair)
  guard (0 < d ∧ d < n ∧ g.keys[i]? = some (pack (base d)))
  let r ← prepare s g m raw
  let k := (state.first + r.binding*state.second)%n
  let a ← g.weights[i]?
  let sᵢ := be 66 (response k r.challenge (a*d))
  let _ ← checkShare g r i sᵢ
  return sᵢ
```

### PartialSigVerify

Parse a canonical 66-byte scalar and check the following equation
against the registered points and key. Zero is allowed.

$$
s_iG=U_i+bV_i+e(a_iP_i).
$$

```lean
def checkShare (g : Roster) (r : Round) (i : Nat) (raw : Bytes) : Option Nat := do
  let sᵢ := num raw
  guard (raw.size = 66 ∧ sᵢ < n)
  let (u,v) ← r.pairs[i]?
  let key ← unpack (← g.keys[i]?)
  let a ← g.weights[i]?
  let diff := plus [u,times r.binding v,times (r.challenge*a) key,base ((n-sᵢ)%n)]
  guard (diff.z = 0)
  return sᵢ
```

### PartialSigAgg

Verify each share. Together the shares account
for $R+eQ_0$. The combiner adds $eT$ exactly once.

$$
s=\left(\sum_i s_i+eT\right)\bmod n,\qquad
sG=R+eQ_0+eTG=R+eQ.
$$

Encode $C(R)\Vert S(s)$ with the [shared Schnorr header](schnorr.md#final-signature-encoding).
Verify the 131-byte signature under $Q$ before returning it. Individual
partial signatures still occupy 66 bytes. The public
offset needs no extra signature bytes. The [mixed vector](../../../testdata/masked521/compact131/tweaked.txt)
uses keys $3G,5G$, tweaks 7 and 11, and the message 1 encoded in 32
bytes. Alice reserves early with test seed 12. Bob uses seed 13 and
knows the message. Both seeds are 32-byte big-endian integers for
testing only. The correction is $18e\bmod n$.

The following function handles an untweaked aggregate. The worked
example below adds the public tweak correction before verification.

```lean
def combine (s : Profile) (g : Roster) (m : Bytes) (pairs shares : List Bytes) :
    Option Bytes := do
  guard (shares.length = g.keys.length)
  let r ← prepare s g m pairs
  let responses ← shares.zipIdx.mapM fun (sᵢ,i) => checkShare g r i sᵢ
  let sig := pack r.nonce ++ be 66 (responses.sum%n)
  guard (verify s g.pk m sig)
  return sig
```

## Worked two-party example

Alice reserves her pair before Bob joins. Bob knows the message
when he generates his pair. Compare their shares and final signature
with the [Go sessions](../../../protocols_test.go).

```lean
def extendedSession (s : Profile) : Option (List (String × Bytes)) := do
  let m := be 32 1
  let first ← reserve s 3 (be 32 12)
  let group ← roster s [pack (base 3),pack (base 5)]
  let (g,t) ← applyTweaks group [be 66 7,be 66 11]
  let alice ← (claim (some first) g 0 none).2
  let bob ← start s g 1 5 (some m) (be 32 13)
  let pairs := [alice.pair,bob.pair]
  let a ← share s alice 3 m pairs
  let b ← share s bob 5 m pairs
  let r ← prepare s g m pairs
  let sig := pack r.nonce ++ be 66 (response ((num a + num b)%n) r.challenge t)
  guard (verify s g.pk m sig)
  return [("aggregate",g.pk), ("nonceA",alice.pair), ("nonceB",bob.pair),
    ("shareA",a), ("shareB",b), ("combined",sig)]
```

## Compatibility and security considerations

### Should the aggregate preserve parity?

Yes. The point $Q$ includes its sign throughout aggregation, tweaking
and verification. Each participant keeps the original signing scalar.
The combiner neither negates shares nor tracks an accumulated sign.
Agreement on the roster and tweaks is still essential.

### Which signatures count as fresh?

The [reservation game](../verification/musig2-security.md) tracks
the final aggregate and message. A released share spends freshness.
The individual-signer reduction still has open conditions on adaptive
choices and solver efficiency.

## Open questions

Should freshness track the ordered roster too? Which nonce inputs can
a hardware wallet bind at reservation time? See [the open security
questions](../open-questions.md#security-proof-gaps).

## Proofs

Run `./lean/check.sh` to compare the excerpts against their Lean
sources and regenerate the transcripts. The group equations hold for
either parity. They establish correctness under their hypotheses.
See the [security experiments](../verification/vcvio.md) for the
separate probability bounds.

<details>
<summary>Read the Lean proofs</summary>

```lean
theorem claim_once (pending : Option Reservation) (g h : Roster) (i j : Nat)
    (m m' : Option Bytes) :
    (claim (claim pending g i m).1 h j m').2 = none := by
  rfl
```

```lean
theorem consumed (s : Profile) (state : Option Secrets) (d : Nat)
    (m : Bytes) (pairs : List Bytes) :
    (attempt s state d m pairs).1 = none := by
  rfl
```

```lean
theorem share (u v b e a d : Nat) :
    response ((u+b*v)%n) e (a*d%n) • generator =
      (u • generator + b • (v • generator)) + e • (a • (d • generator)) := by
  rw [verify_response, public_derivation, reduce_action generator generator_annihilated,
    mul_smul, mul_smul]
```

```lean
theorem aggregate_tweaked (xs : List Share) (e t : Nat)
    (valid : ∀ s ∈ xs, s.response • generator = s.nonce + e • s.key) :
    response ((xs.map Share.response).sum % n) e t • generator =
      (xs.map Share.nonce).sum + e • ((xs.map Share.key).sum + t • generator) := by
  rw [verify_response,sub_eq_iff_eq_add.mp (aggregate_verified xs e valid),
    nsmul_add,add_assoc]
```

</details>
