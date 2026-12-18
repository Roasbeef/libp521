# Adaptor signatures for P521-Schnorr, draft 1

> **Draft 1.** The default Go implementation now follows the [packed points and 256-bit challenge in draft 6](packed.md).

| Proposal | P521-Adaptor |
|---|---|
| Status | Experimental local draft, unnumbered |
| Type | Specification |
| Version | 1 |
| Required profile | [libp521/v1 with SHAKE256](expansion.md) |
| Requires | [P521-Schnorr](schnorr.md) |

## Abstract

A signer pre-signs a message under an adaptor point $T=tG$. Whoever
knows $t$ completes the pre-signature into an ordinary
[P521-Schnorr](schnorr-v1.md) signature, which the unchanged `Verify`
accepts. Anyone who sees both the pre-signature and the completed
signature can extract $t$. The adaptor point occupies 67 bytes, the
pre-signature 133 bytes and the completed signature 132 bytes.

Nothing about the security of this scheme is proven. The
[security notes](../verification/adaptor-security.md) state the
properties we want, what is argued and what is machine checked.

## Motivation

A point time-locked contract (PTLC) pays against a payment point $T$
instead of a hash. Each hop gives its peer a pre-signature on a
transaction under $T$. Learning $t$ lets the peer claim the output, and
the claim publishes a signature from which the other side learns $t$
in turn. The claim must look like any other P521-Schnorr signature,
with the same 132 bytes and the same verifier.

## Algorithms

| Operation | Result | Lean |
|---|---|---|
| [`PreSign(sk, m, T)`](#pre-signing) | 133-byte pre-signature | `preSign`, `adaptorNonce` |
| [`PreVerify(pk, m, T, pre)`](#pre-signature-verification) | True or false | `preVerify` |
| [`Adapt(pre, t)`](#completion) | 132-byte signature | `adapt` |
| [`AdaptVerified(pk, m, T, pre, t)`](#checked-completion) | 132-byte signature that `Verify` accepts, or failure | `adaptChecked` |
| [`Extract(pre, sig, T)`](#extraction) | 66-byte secret or failure | `extract` |

The Go [schnorr package](../../../schnorr/presignature.go) exposes these as
`PreSign`, `PreSignature.Verify`, `PreSignature.Adapt`,
`PreSignature.AdaptVerified` and `PreSignature.Extract`. The definitions below share
[Adaptor.lean](../../../lean/Adaptor.lean) with the notation of the
[Schnorr draft](schnorr-v1.md#specification).

## Specification

### Encodings and sizes

| Value | Encoding | Bytes |
|---|---|---:|
| Adaptor point $T$ | $C(T)$, prefix 02 or 03 then $X(T)$ | 67 |
| Adaptor secret $t$ | $S(t)$ with $1\le t<n$ | 66 |
| Pre-signature | $C(R)\parallel S(s')$ | 133 |
| Completed signature | $X(R)\parallel S(s)$, as in P521-Schnorr | 132 |

The public key is the 66-byte x-only key of P521-Schnorr. The adaptor
point keeps its parity, since $T$ and $-T$ have different secrets.
Reject an adaptor point or carried nonce with an unknown prefix, a
coordinate not below p or no square root, as the
[shared lift](schnorr-v1.md#curve-and-byte-strings) does. Infinity has no
encoding. Reject a response not below n.

### Pre-signing

**`PreSign(sk, m, T)` → pre.** The inputs are those of
[`Sign`](schnorr-v1.md#default-signing-algorithm) plus the 67-byte
adaptor point.

1. Compute $pk$, $d$ and the masked secret $u=S(d)\oplus
   D(66,\text{schnorr/aux},aux)$ exactly as `Sign` does.
2. Derive the nonce under its own tag, binding the encoded adaptor
   point. Reject $k'=0$.

$$
k'=H(\text{schnorr/adaptor/nonce},u,pk,C(T),m).
$$

3. Add the adaptor point. Reject infinity. Normalize the nonce by the
   parity of $R$, not of $k'G$.

$$
\begin{aligned}
R&=k'G+T, & k&=\epsilon(R)k'\bmod n,\\
e&=H(\text{schnorr/challenge},X(R),pk,m), & s'&=(k+ed)\bmod n.
\end{aligned}
$$

4. Set `pre` to $C(R)\parallel S(s')$. Fail if `PreVerify(pk, m, T, pre)`
   returns false. Otherwise return `pre`.

```lean
def adaptorNonce (s : Profile) (a : Nat) (pk tp m aux : Bytes) :=
  let masked := (be 66 a).zipWith (· ^^^ ·) (derive s 66 "schnorr/aux" [aux])
  hash s "schnorr/adaptor/nonce" [masked,pk,tp,m]

def preSign (s : Profile) (sk m aux tp : Bytes) : Option Bytes := do
  let pk ← publicX sk
  guard (aux.size = 32)
  let t ← unpack tp
  let d := num sk
  let a := signed d (base d).y
  let k := adaptorNonce s a pk tp m aux
  guard (k ≠ 0)
  let r := plus [base k,t]
  guard (r.z ≠ 0)
  let e := hash s "schnorr/challenge" [be 66 r.x,pk,m]
  let pre := pack r ++ be 66 (response (signed k r.y) e a)
  guard (preVerify s pk m tp pre)
  return pre
```

The challenge is the one `Verify` will compute for the completed
signature, because it hashes $X(R)$, $pk$ and $m$ and nothing about $T$.

### Pre-signature verification

**`PreVerify(pk, m, T, pre)` → true or false.** Require
$|pre|=133$. Lift $pk$ with even parity, and unpack $T$ and the first
67 bytes of `pre` as $R$. Parse $s'<n$. Hash the 66 bytes of $X(R)$
as `Verify` does.

$$
\begin{aligned}
P&=\mathrm{lift}(pk,0), & e&=H(\text{schnorr/challenge},X(R),pk,m),\\
s'G-eP&\stackrel{?}{=}\epsilon(R)(R-T), & R&\ne T.
\end{aligned}
$$

```lean
def preVerify (s : Profile) (pk m tp pre : Bytes) : Bool :=
  match liftX pk 0, unpack tp, unpack (pre.extract 0 67) with
  | some key, some t, some r =>
    let z := num (pre.extract 67 133)
    let e := hash s "schnorr/challenge" [pre.extract 1 67,pk,m]
    let q := plus [base z,times (n-e) key]
    let u := plus [r,negate t]
    let w := if r.y % 2 = 0 then u else negate u
    pre.size == 133 && z < n && u.z != 0 && q.z == w.z && q.x == w.x && q.y == w.y
  | _, _, _ => false
```

Rejecting $R=T$ matches the signer, which never uses a zero nonce.
Only the key holder can produce such a pre-signature, and its response
$s'=ed$ alone would reveal $d$.

### Completion

**`Adapt(pre, t)` → sig.** Parse the prefix of `pre` as 02 or 03,
$s'<n$ and $1\le t<n$. Add $t$ when the prefix is 02 and $-t$ when it
is 03.

$$
s=(s'+\epsilon(R)t)\bmod n,\qquad \sigma=X(R)\parallel S(s).
$$

```lean
def adapt (pre t : Bytes) : Option Bytes := do
  guard (pre.size = 133 ∧ t.size = 66)
  let tag := pre[0]!.toNat
  let z := num (pre.extract 67 133)
  let y := num t
  guard ((tag = 2 ∨ tag = 3) ∧ z < n ∧ 0 < y ∧ y < n)
  return pre.extract 1 67 ++ be 66 ((z + signed y tag) % n)
```

Adapt does not see $T$, the key or the message. If `pre` passed
`PreVerify` for $T$ and $tG=T$, then $sG-eP=\epsilon(R)R$, the nonce
point `Verify` reconstructs. A caller that is not sure of $t$ or of the
pre-signature should use `AdaptVerified` below.

### Checked completion

**`AdaptVerified(pk, m, T, pre, t)` → sig.** Complete only with the
secret of the given adaptor point, and return the result only if
`Verify` accepts it, as `Sign` checks its own output. In order:

1. Require $|t|=66$ and $tG=T$, comparing the compressed encodings.
2. Compute `sig = Adapt(pre, t)`. Fail if it fails.
3. Fail if `Verify(pk, m, sig)` returns false. Otherwise return `sig`.

```lean
def adaptChecked (s : Profile) (pk m tp pre t : Bytes) : Option Bytes := do
  guard (t.size = 66 ∧ compressed (num t) = tp)
  let sig ← adapt pre t
  guard (verify s pk m sig)
  return sig
```

The first step rejects a pre-signature made under another adaptor
point $T'$ even when completing it with the secret of $T'$ would give
a valid signature. A signature returned here therefore reveals the
secret of $T$ to anyone holding `pre`. Steps 1 and 3 together imply
the pre-verification equation for $R$ and $T$, so `PreVerify` is not
repeated. They do not exclude $R=T$, which only the key holder can
produce.

### Extraction

**`Extract(pre, sig, T)` → t.** Require the first 66 bytes of `sig` to
equal $X(R)$ from `pre`. Parse $s'<n$ and $s<n$. Return the secret
only if it multiplies G to $T$.

$$
t=\epsilon(R)(s-s')\bmod n,\qquad tG\stackrel{?}{=}T.
$$

```lean
def extract (pre sig tp : Bytes) : Option Bytes := do
  guard (pre.size = 133 ∧ sig.size = 132)
  let tag := pre[0]!.toNat
  let z := num (pre.extract 67 133)
  let s := num (sig.extract 66 132)
  guard ((tag = 2 ∨ tag = 3) ∧ sig.extract 0 66 = pre.extract 1 67 ∧ z < n ∧ s < n)
  let y := signed ((s + n - z) % n) tag
  guard (y ≠ 0 ∧ compressed y = tp)
  return be 66 y
```

### Parity

The pre-signature carries $C(R)$ for $R=k'G+T$, the nonce point of the
completed signature before its parity is fixed. The signer normalizes
by the parity of $R$, so the completed signature's nonce is
$\epsilon(R)R$, which has even y and x coordinate $X(R)$. Completion
adds $\epsilon(R)t$ and extraction multiplies the difference of the
responses by $\epsilon(R)$. Extraction therefore recovers $t$ itself,
never $-t$, for the $T$ given in compressed form. With prefix 02 the
secret is added and with prefix 03 it is subtracted. Adding $t$
regardless of the prefix gives a signature `Verify` rejects whenever
$R$ has odd y.

### Worked example

[adaptor.txt](../../../testdata/adaptor.txt) uses sk = S(3),
auxiliary integer 4 in 32 bytes and the message `libp521`, as in the
[Schnorr example](schnorr-v1.md#worked-example). It pre-signs under
$T=5G$ and $T=7G$. The first carried nonce point has even y and the
second odd y, so the pre-signatures start with 02 and 03. Each record
lists the adaptor point, the pre-signature, the completed signature
and the extracted secret. See [the vector page](vectors.md#adaptor-signatures)
for the replay commands.

## Rationale

**Why carry C(R)?** Completion and extraction need $\epsilon(R)$. The
x coordinate alone does not fix it. A pre-signature could instead
carry $k'G$, but then every verifier would add $T$ to recover the
coordinate it hashes. Carrying $R$ costs one byte over an ordinary
signature.

**Why a separate nonce tag that binds T?** Two Schnorr equations that
share a nonce and differ in their challenges reveal the key. A
pre-signature and a signature on the same message, or two
pre-signatures under different adaptor points, would be such a pair if
they shared $k'$. The separate tag keeps
`Sign` and `PreSign` from sharing a nonce derivation, and binding
$C(T)$ makes the nonce depend on the adaptor point. Both hold only up
to collisions of $H$.

**Why does Extract take T?** A signature with the same $X(R)$ but an
unrelated response would otherwise produce an unrelated scalar. The
check $tG=T$ turns that into a failure. It costs one fixed-base
multiplication on public data.

**Why not add the adaptor point to the challenge?** The completed
signature has to verify under the unchanged verifier, whose challenge
covers only $X(R)$, $pk$ and $m$.

## What is and is not claimed

The Lean draft and the Go code agree on the vectors. The
[algebraic identities](#proofs) are machine checked for scalars below
n: honest pre-signatures satisfy the pre-verification equation, any
response satisfying it completes to the equation `Verify` checks, and
any response satisfying `Verify`'s equation for the same key, message
and nonce point as a pre-verified response reveals a scalar whose
multiple of G is $T$. The step from
that group equation to byte-level acceptance by `Verify` is argued in
prose, not checked. No Go function in this draft has a Goose proof.
Unforgeability and the other security properties are open. See the
[security notes](../verification/adaptor-security.md).

## Open questions

* MuSig2 adaptor signing is not part of this draft. It needs the
  adaptor point in the binding and challenge nonce, a changed partial
  signature check and an aggregate that fails `Verify` until completed.
  That changes the session API rather than extending it.
* Should the adaptor point be x-only? It would save one byte and force
  the secret holder to normalize $t$, which a PTLC route may not allow.
* Should a pre-signature carry a packed parity bit instead of a prefix
  byte, as the [x-only question](schnorr-v1.md#do-we-still-want-x-only-keys-and-nonces)
  asks for signatures?

## Reference implementation and tests

[internal/curve/adaptor.go](../../../internal/curve/adaptor.go)
implements the algorithms and [schnorr/presignature.go](../../../schnorr/presignature.go)
wraps them in the public API. Run
`go test -run 'Adaptor|PreSign|PreVerify|Adapt|Extract' ./internal/curve ./schnorr`
for both nonce parities, the vectors and the rejection cases.
`./lean/check.sh` regenerates the vectors and runs the rejection cases
of the Lean draft.

## Proofs

Each block comes from [AdaptorGroup.lean](../../../lean/AdaptorGroup.lean).
Here `flip y Q` is $Q$ when y is even and $-Q$ otherwise.

<details>
<summary>Completing adds the signed secret</summary>

```lean
theorem adapt_scalar (k e d t y : Nat) (hk : k < n) (ht : t < n) :
    (response (signed k y) e d + signed t y) % n =
      response (signed ((k+t)%n) y) e d := by
  apply cast_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  simp only [response, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  rw [signed_cast _ _ hk.le, signed_cast _ _ ht.le,
    signed_cast _ _ (Nat.mod_lt _ (by decide)).le, ZMod.natCast_mod, Nat.cast_add]
  split <;> ring
```

</details>

<details>
<summary>Subtracting the responses recovers the secret</summary>

```lean
theorem extract_scalar (z t y : Nat) (hz : z < n) (ht : t < n) :
    signed (((z + signed t y) % n + n - z) % n) y = t := by
  have diff : ((z + signed t y) % n + n - z) % n = signed t y := by
    apply cast_inj (Nat.mod_lt _ (by decide)) (signed_lt _ _ ht)
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod,
      ZMod.natCast_self, Nat.cast_add]
    ring
  rw [diff, signed_signed _ _ ht]
```

</details>

<details>
<summary>Honest pre-signatures pass pre-verification</summary>

```lean
theorem presign_equation (k e d t y : Nat) (hk : k < n) :
    response (signed k y) e d • generator - e • (d • generator) =
      flip y ((k • generator + t • generator) - t • generator) := by
  rw [schnorr_response, normalize_key _ _ hk, add_sub_cancel_right]
  rfl
```

</details>

<details>
<summary>Any pre-verified response completes to Verify's equation</summary>

```lean
theorem adapt_equation (z e t y : Nat) (key nonce : curve.Point) (ht : t < n)
    (pre : z • generator - e • key = flip y (nonce - t • generator)) :
    ((z + signed t y) % n) • generator - e • key = flip y nonce := by
  rw [reduce_action generator generator_annihilated, add_smul, normalize_key _ _ ht,
    add_sub_right_comm, pre]
  unfold flip
  split <;> abel
```

</details>

<details>
<summary>Any completion with the same nonce reveals the secret</summary>

```lean
theorem extract_equation (z s e t y : Nat) (key nonce : curve.Point) (hz : z < n)
    (pre : z • generator - e • key = flip y (nonce - t • generator))
    (sig : s • generator - e • key = flip y nonce) :
    signed ((s + n - z) % n) y • generator = t • generator := by
  have diff : ((s + n - z) % n) • generator = s • generator - z • generator := by
    rw [reduce_action generator generator_annihilated, eq_sub_iff_add_eq, ← add_smul,
      show s + n - z + z = s + n by omega, add_smul, generator_annihilated, add_zero]
  rw [normalize_key _ _ (Nat.mod_lt _ (by decide)), diff]
  rw [sub_eq_iff_eq_add] at pre sig
  rw [pre, sig]
  unfold flip
  split <;> abel
```

</details>
