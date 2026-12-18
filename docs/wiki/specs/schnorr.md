# Schnorr signatures over P-521

**P521-Schnorr · Draft 5 · Experimental, unnumbered.** This adapts
[BIP 340](https://bips.dev/340/) for the `libp521/v5` profile.
The [original draft](schnorr-v1.md) uses a different transcript.
The profiles are incompatible, even when two values have the same length.

## Abstract

A public key encodes the full point $P=dG$. A signature contains
a packed nonce point $R$ and one response scalar $s$. Keeping the
parity of both points costs no extra byte and removes both even-y
normalization steps. Messages are arbitrary byte strings.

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
F("libp521/v5") || F("SHAKE256") || F(tag) || U64(L) || F(x1) || ... || F(xm)
```

For a full-width scalar, $H$ interprets a 66-byte result as an integer
and reduces it modulo $n$. The output length is part of the hash input.
[Expansion and encodings](expansion.md) explains the choice of lengths.

```lean
def frame (a : Bytes) := be 8 a.size ++ a

def derive (s : Profile) (size : Nat) (label : String) (parts : List Bytes) : Bytes :=
  let header := frame (text "libp521/v5") ++ frame (text s.id) ++ frame (text label) ++ be 8 size
  s.expand (parts.foldl (fun acc a => acc ++ frame a) header) size

def hash (s : Profile) (label : String) (parts : List Bytes) :=
  num (derive s 66 label parts) % n
```

### Public key generation

**PubKeyGen** accepts a 66-byte secret $0<d<n$. Return $C(dG)$.
For an existing SEC key, decode the point and pack it with its original
parity. The historical Lean name `publicX` now returns both coordinates
in packed form.

```lean
def publicX (sk : Bytes) : Option Bytes := do
  guard (sk.size = 66 ∧ 0 < num sk ∧ num sk < n)
  return pack (base (num sk))
```

### Default signing algorithm

**Sign** takes a key, message $m$ and 32 auxiliary bytes. The default
auxiliary value is all zeros. XOR the secret encoding with the expanded
auxiliary input. This step masks the secret for nonce derivation.
The 66 mask bytes are a byte string, never a scalar.

$$
\begin{aligned}
P &= dG, \quad w=S(d)\oplus D(66,\text{schnorr/aux},\mathrm{aux}),\\
k &= H(\text{schnorr/nonce},w,C(P),m), \quad R=kG,\\
e &= \mathrm{int}_{\mathrm{be}}(D(32,\text{schnorr/challenge},C(R),C(P),m)),\\
s &= (k+ed)\bmod n.
\end{aligned}
$$

Reject $k=0$. Return $C(R)\Vert S(s)$, 132 bytes in total, only
after verifying the result. The challenge is a separate request for
32 bytes. Truncating a 66-byte request changes the hash input.

```lean
def shortChallenge (s : Profile) (parts : List Bytes) :=
  num (derive s 32 "schnorr/challenge" parts) % (2^256)

def response (k e d : Nat) := (k+e*d)%n

def schnorr (s : Profile) (d : Nat) (msg aux : Bytes) : Bytes :=
  let pk := pack (base d)
  let mask := derive s 66 "schnorr/aux" [aux]
  let masked := (be 66 d).zipWith (· ^^^ ·) mask
  let k := hash s "schnorr/nonce" [masked,pk,msg]
  let rx := pack (base k)
  let e := shortChallenge s [rx,pk,msg]
  rx ++ be 66 (response k e d)

def signChecked (s : Profile) (sk m aux : Bytes) : Option Bytes := do
  let pk ← publicX sk
  guard (aux.size = 32)
  let d := num sk
  let masked := (be 66 d).zipWith (· ^^^ ·) (derive s 66 "schnorr/aux" [aux])
  guard (hash s "schnorr/nonce" [masked,pk,m] ≠ 0)
  let sig := schnorr s d m aux
  guard (verify s pk m sig)
  return sig
```

### Verification

**Verify** decodes $P,R,s$ and rejects malformed input. Compute $e$
as above from the packed nonce, packed key and message, in that order.
Check $sG=R+eP$. The Go verifier computes $sG-eP$, rejects infinity
and compares its entire packed encoding against $C(R)$.

```lean
def equation (profile : Profile) (pk m sig : Bytes) : Option Equation := do
  guard (sig.size = 132)
  let key ← unpack pk
  let rx := sig.extract 0 66
  let nonce ← unpack rx
  let s := num (sig.extract 66 132)
  guard (s < n)
  return ⟨key,nonce,s,shortChallenge profile [rx,pk,m]⟩

def verify (s : Profile) (pk m sig : Bytes) : Bool :=
  match equation s pk m sig with
  | none => false
  | some t =>
    let q := plus [base t.response,times (n-t.e) t.key]
    q.z != 0 && q.y % 2 == t.nonce.y % 2 && q.x == t.nonce.x
```

### Randomized batch verification

**BatchVerify** decodes both points with their supplied parity, fixes
every challenge before drawing weights, and checks

$$
\left(\sum_i a_i s_i \bmod n\right)G
=\sum_i a_i R_i+\sum_i(a_i e_i\bmod n)P_i.
$$

Reject an empty batch. Verify a singleton directly. Set $a_1=1$ and
draw 66 fresh bytes per subsequent coefficient, clearing the top seven
bits. Report a read failure or a draw outside $[1,n)$ as an error.
See [batch verification](../implementation/batch.md) and the
[algebraic completeness proof](../../../lean/Batch.lean).

Reject malformed signatures before sampling. For a fixed batch with
at least one invalid equation, independent uniform nonzero weights
limit the chance of cancellation to $1/(n-1)$, conditional on sampling
success. The Go API reports a sampling failure separately.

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

## Compatibility and security considerations

### Do we still want x-only keys and nonces?

No. If $P$ has odd y, changing $d$ to $n-d$ changes the encoded key
and the challenge. An x-only key from an old wallet supplies no parity
bit. Never infer the profile from the length or reuse a signing nonce
across profiles.

See the [single-signer reduction](../verification/schnorr-short.md)
for why the shorter challenge works in the bounded random-oracle game.
The theorem does not establish a concrete security level for SHAKE256.

## Reference implementation and tests

Compare [Go](../../../schnorr/signature.go) with the [signature
transcript](../../../testdata/short256/shake256.txt). Flip only the
parity bit of $R$ and verify that the original message no longer passes.
[The executable checks](../../../lean/CheckDrafts.lean) also flip the
public key's sign and exercise malformed batches.

## Open questions

How should hardware wallets negotiate the profile and supply auxiliary
randomness? Should a signer always require a fresh auxiliary input?

## Proofs

Run `./lean/check.sh` to compare the excerpts against their Lean
sources and regenerate the transcripts. The group equations hold for
either parity. They establish correctness under their hypotheses.
See the [security experiments](../verification/vcvio.md) for the
separate probability bounds.

<details>
<summary>Read the Lean proofs</summary>

```lean
theorem verify_response (k e d : Nat) :
    response k e d • generator = k • generator + e • (d • generator) :=
  sub_eq_iff_eq_add.mp (schnorr_response k e d)
```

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

```lean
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
```

</details>
