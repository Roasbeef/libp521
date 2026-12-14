# Packed points and 66-byte scalar draws over P-521, draft 4

Draft 4 combines the scalar map in [PR #12](https://github.com/Roasbeef/libp521/pull/12)
and the point encoding in [PR #13](https://github.com/Roasbeef/libp521/pull/13).
It updates the [HD](hd.md), [Schnorr](schnorr.md), [MuSig2](musig2.md)
and [adaptor](adaptor.md) proposals together.

Why keep the sign? A P-521 x coordinate takes 521 of the 528 bits in
66 bytes. We can distinguish $P$ from $-P$ without another byte.
We can also use the same point in a derivation path, a signing roster
and a verifier without first changing the sign of the secret.

| Object | Draft 1 bytes | Draft 4 bytes |
|---|---:|---:|
| HD or individual MuSig2 public key | 67 | 66 |
| Schnorr or aggregate verification key | 66 | 66 |
| Schnorr signature | 132 | 132 |
| Key and signature together | 198 | 198 |
| MuSig2 public nonce pair | 134 | 132 |
| Partial signature | 66 | 66 |
| Adaptor pre-signature | 133 | 132 |
| Proposed binary HD envelope | 147 | 146 |

## Profile history

| Domain | Signing keys and commitments | Scalar draw | HD expansion | HD format |
|---|---|---:|---:|---|
| [`libp521/v1`](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a) | x-only | 98 | 162 | `01` |
| [`libp521/v2`](https://github.com/Roasbeef/libp521/tree/1a7dd77c9eadc101af1a216560a207bde8a3181a) | x-only | 66 | 130 | `02` |
| [`libp521/v3`](https://github.com/Roasbeef/libp521/tree/0bc5e768eda96d2da4974345478c156b64f9ab45) | packed | 98 | 162 | `03` |
| [`libp521/v4`](../../../testdata/packed66/) | packed | 66 | 130 | `04` |

The domain enters every hash. The same seed derives a different wallet
in each row. The [Go regression test](../../../protocols_test.go)
checks earlier signatures under the original public bytes, compares
master keys and chain codes, and checks the aggregate key. A public
key's bytes alone cannot identify the domain.

## Point encoding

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

```lean
def word (x parity : Nat) := x + (parity % 2) * 2^527

def pack (q : J) : Bytes := be 66 (word q.x q.y)
```

[ParsePacked and SerializePacked](../../../keys.go) expose this codec.
The root package still uses `ParsePubKey` and `SerializeCompressed`
for 67-byte SEC input and output. The Schnorr package uses packed points
for `ParsePubKey` and `SerializePubKey`.

<details><summary>Lean proof that decoding recovers the original point</summary>

```lean
theorem roundtrip (x y : K) (h : curve.Nonsingular x y) :
    unpack (pack ⟨x.val,y.val,1⟩) = some ⟨x.val,y.val,1⟩ := by
  have hx : x.val < p := modulus_eq ▸ x.val_lt
  have small : x.val < 2^527 := lt_trans hx (by decide)
  have bound : word x.val y.val < 256^66 := by unfold word; omega
  have lo : word x.val y.val % 2^527 = x.val := by unfold word; omega
  have hi : word x.val y.val / 2^527 = y.val%2 := by unfold word; omega
  change unpack (be 66 (word x.val y.val)) = _
  rw [unpack, ite_eq_left (by simp [be]), Triple.num_be _ _ bound, lo, hi]
  exact liftX_recovers _ x y h (by simp [be]) (num_x _ small)
```

The converse, [canonical](../../../lean/PackedProofs.lean), proves
that re-encoding any successful decode reproduces the entire input.

</details>

## Domain separation

Use the framing and integer byte order of [draft 1](expansion.md)
with this exact input to SHAKE256. Each `F` prefixes a byte string
with its length as a big-endian unsigned 64-bit integer.

    F("libp521/v4") || F("SHAKE256") || F(tag) || U64(L) ||
    F(input1) || ... || F(inputN)

Write $D(L,\ldots)$ for the resulting $L$ bytes and $H(\ldots)$ for
the big-endian integer from $D(66,\ldots)$ reduced modulo $n$.
All tags below are ASCII. Bind the profile out of band before creating
keys or nonces. Even points have the same encoding as their old x-only
keys, so length and prefix cannot identify the profile. Never auto-detect
a profile, retry under an older one or reuse a nonce across versions.

## Why 66 bytes?

[Draft 1](expansion.md) followed the generic sizing rule in
[RFC 9380, section 5](https://www.rfc-editor.org/rfc/rfc9380.html#section-5).
For a 521-bit modulus and a 256-bit statistical target that gives
$\lceil(521+256)/8\rceil=98$ bytes. Here we know more about the
group order $n$. Write $d=2^{521}-n$. The gap is only 259 bits long.

$$
M=2^{528}=128n+r,\qquad r=128d<n.
$$

Count the preimages. The first $r$ residues have 129 each and all
others have 128. For one fresh uniform draw, the total variation
distance from uniform on scalars is

$$
\delta=\frac{r(n-r)}{nM}\approx 2^{-262.49}.
$$

The [Lean comparison](../../../lean-vcv/P521WideChallenge.lean)
bounds this distance between $2^{-263}$ and $2^{-262}$. For 98 bytes
it lies between $2^{-266}$ and $2^{-265}$. The [security games](../verification/vcvio.md#packed-points)
count fresh replacements, preserving repeated answers.

For $x=l+2^{521}h$ with $0\le l<2^{521}$ and $0\le h<128$, the
[reducer](../../../internal/curve/expand.go) computes $l+hd<2n$.
The [Goose proof](../../../lean-goose/Wide.lean) follows five
multiply-adds and a single masked subtraction. All 528 input bits
contribute. A serialized scalar still has to be below $n$, and
randomized batch verification still samples by rejection.

```lean
def hash (s : Profile) (label : String) (parts : List Bytes) :=
  num (derive s 66 label parts) % n
```

The mask, nonce and challenge now have the same output width. The
[framed tags](../../../lean-vcv/SchnorrRoute.lean) distinguish them.
Use the mask bytes directly. Only scalar draws go through the reducer.

## HD derivation

**MasterKeyGen** accepts a seed of 32 through 64 bytes. Expand
`hd/master` on the seed to 130 bytes. Reduce the first 66 bytes modulo
$n$ to obtain the master secret, reject zero and keep the last 64 as
the chain code. Even the master changes because the domain changed.

The 130-byte result fits in one [136-byte SHAKE256 output block](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=29).
The split is the same for every level of the tree.

```lean
def split (s : Profile) (label : String) (parts : List Bytes) : Nat × Bytes :=
  let buf := derive s 130 label parts
  (num (buf.extract 0 66) % n, buf.extract 66 130)
```

**CKDpriv and CKDpub** use the same split. With parent chain code $c$
and big-endian four-byte index $i$, use `hd/normal` on $(c,C(P),i)$
for $i<2^{31}$. For hardened children use `hd/hardened` on $(c,S(d),i)$
and require a private parent. A zero tweak is allowed. Fail at the
requested index if the private result is zero or the public result is
infinity. **Neuter** keeps the chain code and replaces $d$ with $dG$.

$$
d'=(d+t)\bmod n,\qquad P'=P+tG.
$$

```lean
def child (s : Profile) (parent : Nat × Bytes) (i : Nat) : Nat × Bytes :=
  let hard := i ≥ 2^31
  let data := if hard then be 66 parent.1 else pointBytesOf parent.1
  let label := if hard then "hd/hardened" else "hd/normal"
  let (t,c) := split s label [parent.2,data,be 4 i]
  ((parent.1+t)%n,c)
```

The [normal_child theorem](../../../lean/PackedProofs.lean) connects
that tweak to the group equation. Use the first four bytes of
$D(32,\text{hd/id},C(P))$ for the parent fingerprint. In the
[provisional envelope](hd.md), use version `04`, profile `01` and
a final 66-byte field containing $S(d)$ for kind `00` or $C(P)$ for
kind `01`. The kind is explicit. The private field needs no padding.
The envelope remains a specification and [vector](../../../testdata/packed66/hd.txt)
only.

## Schnorr and batch verification

**Sign** keeps the actual secret and nonce. For 32 auxiliary bytes
(default zero), compute

$$
\begin{aligned}
P &= dG, \quad w=S(d)\oplus D(66,\text{schnorr/aux},\mathrm{aux}),\\
k &= H(\text{schnorr/nonce},w,C(P),m), \quad R=kG,\\
e &= H(\text{schnorr/challenge},C(R),C(P),m),\\
s &= (k+ed)\bmod n.
\end{aligned}
$$

Reject zero $d$ or $k$. Self-verify before returning $C(R)\Vert S(s)$.
**Verify** parses canonical points and a scalar and checks $sG=R+eP$.
The [Go verifier](../../../internal/curve/schnorr.go) reconstructs
$sG-eP$ and compares its canonical encoding to the supplied bytes.

```lean
def schnorr (s : Profile) (d : Nat) (msg aux : Bytes) : Bytes :=
  let pk := pointBytesOf d
  let k := hash s "schnorr/nonce" [maskSecret s d aux,pk,msg]
  let r := pointBytesOf k
  let e := hash s "schnorr/challenge" [r,pk,msg]
  r ++ be 66 (response k e d)
```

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

## MuSig2

**KeySort and KeyAgg** optionally sort packed encodings lexicographically.
Require at least two distinct participants and reject duplicates.
Hash the concatenated roster as one field with $D(64,\text{musig/list},\ldots)$
to get $L$. The second weight is one. For every other participant use
$a_i=H(\text{musig/weight},L,C(P_i))$ and reject zero. Keep the full
$Q=\sum_i a_iP_i$ and reject infinity.

**NonceGen** uses 32 fresh random bytes, $S(d_i)$, $C(P_i)$, $L$ and
$C(Q)$, in order. When the 32-byte message is known, append it and
use $H$ with `musig/nonce1` and `musig/nonce2`. Otherwise omit the
message and use `musig/pre/nonce1` and `musig/pre/nonce2`. Reject a zero
nonce. Publish $C(U_i)\Vert C(V_i)$ for $U_i=u_iG$ and $V_i=v_iG$.
Register one pair per signer in roster order, skipping the local signer.
Reject duplicate pairs, checking only occupied roster slots. Two
all-zero encodings form a valid pair. Consume the local pair on the first
signing attempt, including failure.

**NonceAgg and GetSessionValues** sum each column to $U,V$ and bind
the message before computing

$$
b=H(\text{musig/binding},C(U),C(V),C(Q),m),\quad R=U+bV.
$$

Reject infinity for $U,V,R$. Use the Schnorr challenge with $Q$ as
the public key. The weights and nonce scalars keep their original signs.

**Sign, PartialSigVerify and PartialSigAgg** compute and check each
share before summing responses modulo $n$. Verify the final Schnorr
signature under $Q$ before returning it.

$$
s_i=(u_i+bv_i+ea_id_i)\bmod n,\qquad
s_iG=U_i+bV_i+e(a_iP_i).
$$

<details><summary>Lean proof of the share equation</summary>

```lean
theorem share (u v b e a d : Nat) :
    response ((u+b*v)%n) e (a*d%n) • generator =
      (u • generator + b • (v • generator)) + e • (a • (d • generator)) := by
  rw [verify_response, public_derivation, reduce_action generator generator_annihilated,
    mul_smul, mul_smul]
```

[aggregate_verified](../../../lean/Coordinates.lean) sums the verified
equations for arbitrary roster lengths. The [two-party oracle](../../../lean/Packed.lean)
knows both scalars. The Go sessions exchange only commitments and shares.

</details>

## Adaptor signatures

**PreSign** substitutes `schnorr/adaptor/nonce` with fields
$(w,C(P),C(T),m)$ for the ordinary nonce derivation. For $T=tG$,
use $R=kG+T$ with the same Schnorr challenge as the final signature.
Reject zero $k$, infinity and $R=T$. Keep pre-signatures and signatures
in distinct types. They now have the same wire length and shape.

$$
s'=k+ed\bmod n,\quad s'G-eP=R-T,\quad
s=(s'+t)\bmod n,\quad t=(s-s')\bmod n.
$$

**PreVerify** checks the middle point equation before completion.
**AdaptVerified** checks $tG=T$, excludes $R=T$ and verifies the
completed signature. **Extract** requires the same packed $R$ in
both signatures and checks the recovered nonzero secret against $T$.
The sign of $t$ is independent of $R$.

<details><summary>Lean proofs of completion and scalar recovery</summary>

```lean
theorem complete (z e t : Nat) (key r : curve.Point)
    (pre : z • generator - e • key = r - t • generator) :
    ((z+t)%n) • generator - e • key = r := by
  rw [public_derivation, add_sub_right_comm, pre, sub_add_cancel]

theorem extract (z t : Nat) (hz : z < n) (ht : t < n) :
    ((z+t)%n + n - z)%n = t := by
  exact extract_scalar z t hz ht
```

</details>

## What can we replay?

Run `./lean/check.sh`, `(cd lean && lake build Proofs)` and `go test ./...`.
The [packed oracle](../../../lean/Packed.lean) computes successful
transcripts. The [vectors](../../../testdata/packed66/) cover the HD
tree, Schnorr, both nonce modes and both adaptor parities. Go also
tests invalid encodings and flipped parity. The [theorems](../../../lean/PackedProofs.lean)
cover the codec and group equations. They do not prove the entire
transcript, the Go implementation or unforgeability.

[Goose](../../../lean-goose/README.md) checks the translated parsing,
hashing, HD derivation, Schnorr, batch and MuSig2 paths. The
[inventory](../verification/coverage.md) lists the individual contracts
and the adaptor functions. The [VCVio experiments](../verification/vcvio.md#packed-points)
use packed keys and nonces. The [x-only proofs](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a) can be replayed
at the draft 1 revision.

The HD exposure game models the disclosed parent key and chain code.
It does not model metadata leakage from the envelope. MuSig2 still
needs a reduction for malicious cosigners. [Matched adaptor pairs](../verification/adaptor-security.md) have a discrete-log bound.
Adaptive adaptor security and the
external framing of signatures and pre-signatures remain open.
