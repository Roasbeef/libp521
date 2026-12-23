# Packed points and a 256-bit Schnorr challenge over P-521, draft 6

> This page records draft 6. See [Waystone signing](waystone.md) for
> the Go implementation on this branch and the remaining proof obligations.

Draft 6 keeps the [short challenge](https://github.com/Roasbeef/libp521/pull/16)
and [compact signature](https://github.com/Roasbeef/libp521/pull/17)
from draft 5. It takes the low 521 bits of each 66-byte scalar draw.
This changes master keys, child derivation, nonces, key weights and
nonce bindings. Keep the profile alongside the seed when backing up
a wallet. Restoring a v5 seed with v6 produces a different tree.

Why keep the sign? A P-521 x coordinate takes 521 of the 528 bits in
66 bytes. We can distinguish $P$ from $-P$ without another byte.
We can also use the same point in a derivation path, a signing roster
and a verifier without first changing the sign of the secret.

| Object | Draft 1 bytes | Draft 6 bytes |
|---|---:|---:|
| HD or individual MuSig2 public key | 67 | 66 |
| Schnorr or aggregate verification key | 66 | 66 |
| Schnorr signature | 132 | 131 |
| Key and signature together | 198 | 197 |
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
| `libp521/v5` ([131-byte wire signatures](../../../testdata/compact131/), [132-byte expanded components](../../../testdata/short256/)) | packed | 66 | 130 | `05` |
| `libp521/v6` ([131-byte wire signatures](../../../testdata/masked521/compact131/), [132-byte expanded components](../../../testdata/masked521/)) | packed | 66 | 130 | `06` |

Both v5 and v6 draw a separate 32-byte Schnorr challenge. Earlier profiles
use the scalar draw width for the challenge too. Changing the domain
also separates nonce generation. Reusing a nonce with two different
challenges would expose the signing secret.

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

Use the framing and integer byte order of [draft 1](expansion-v1.md)
with this exact input to SHAKE256. Each `F` prefixes a byte string
with its length as a big-endian unsigned 64-bit integer.

    F("libp521/v6") || F("SHAKE256") || F(tag) || U64(L) ||
    F(input1) || ... || F(inputN)

Write $D(L,\ldots)$ for the resulting $L$ bytes and $H(\ldots)$ for
the low 521 bits of the big-endian integer from $D(66,\ldots)$,
interpreted in scalar arithmetic.
All tags below are ASCII. Bind the profile out of band before creating
keys or nonces. Even points have the same encoding as their old x-only
keys, so length and prefix cannot identify the profile. Never auto-detect
a profile, retry under an older one or reuse a nonce across versions.

## Why 66 bytes?

[Draft 1](expansion-v1.md) followed the generic sizing rule in
[RFC 9380, section 5](https://www.rfc-editor.org/rfc/rfc9380.html#section-5).
For a 521-bit modulus and a 256-bit statistical target that gives
$\lceil(521+256)/8\rceil=98$ bytes. Here we know more about the
group order $n$. Write $d=2^{521}-n$. The gap is only 259 bits long.

Draft 5 folded the seven high bits back into the scalar. Following
[the mailing list discussion](https://delvingbitcoin.org/t/exploring-p-521-for-bitcoin-bip-32-schnorr-and-musig2/3723/4),
we instead take exactly 521 bits. Our convention keeps the low bits.
Each 521-bit value has 128 preimages among the 66-byte strings.
An ideal uniform draw thus gives a uniform integer below $T=2^{521}$.

In scalar arithmetic, $n$ and zero represent the same residue.
The first $d=T-n$ residues have two preimages each in $[0,T)$.
All others have one. The exact statistical distance from uniform
on scalars is

$$
\delta=\frac{d(n-d)}{nT}\approx 2^{-262.49}.
$$

[Lean](../../../lean-vcv/P521WideChallenge.lean) checks the distribution
and the comparison to the 528-bit and 784-bit alternatives. The
[security games](../verification/vcvio.md#packed-points) keep all
66 bytes for later queries, including the discarded bits.

The [Go implementation](../../../internal/curve/expand.go) masks the
top limb. Since $T<2n$, a single conditional subtraction yields a
canonical scalar, including zero when the retained bits equal $n$.
[Goose](../../../lean-goose/Wide.lean) proves that step. This skips
the five multiply-adds used to fold in the high bits. No extra draw
occurs. Serialized scalars at or above $n$ still fail to parse, and
randomized batch verification still samples by rejection.

```lean
def hash (s : Profile) (label : String) (parts : List Bytes) :=
  num (derive s 66 label parts) % 2^521 % n
```

The mask and nonce each use 66 bytes. Keep every bit of the XOR mask.
Apply the 521-bit rule only to the nonce draw. For the challenge, read the entire 32-byte output
as an unsigned big-endian integer. Every value fits below $n$, including
zero. The length in the [framed input](../../../lean-vcv/SchnorrRoute.lean)
is 32, so truncating a 66-byte request gives a different challenge.

## HD derivation

**MasterKeyGen** accepts a seed of 32 through 64 bytes. Expand
`hd/master` on the seed to 130 bytes. Apply the 521-bit rule to the first 66 bytes to obtain the master secret, reject zero and keep the last 64 as
the chain code. Even the master changes because the domain changed.

The 130-byte result fits in one [136-byte SHAKE256 output block](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf#page=29).
The split is the same for every level of the tree.

```lean
def split (s : Profile) (label : String) (parts : List Bytes) : Nat × Bytes :=
  let buf := derive s 130 label parts
  (num (buf.extract 0 66) % 2^521 % n, buf.extract 66 130)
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
[provisional envelope](hd.md), use version `06`, profile `01` and
a final 66-byte field containing $S(d)$ for kind `00` or $C(P)$ for
kind `01`. The kind is explicit. The private field needs no padding.
The envelope remains a specification and [vector](../../../testdata/masked521/hd.txt)
only.

## Final signature encoding

A 521-bit number needs 66 bytes. Only one bit in the first byte
belongs to the number. For the nonce point $R$, we also store the
parity of its y coordinate. So the first two bytes shown below,
one from each half, hold just three bits of data between them.

```text
Expanded (132 bytes)
  [y000000x][65 bytes of x][0000000s][65 bytes of s]
       1    +      65      +    1    +      65       = 132

On the wire (131 bytes)
  [y00000sx][65 bytes of x]          [65 bytes of s]
       1    +      65                +      65       = 131
```

Here `y` is the parity bit, `x` is bit 520 of the nonce x coordinate
and `s` is bit 520 of the response. For example, the first bytes
`0x81` and `0x01` become `0x83`. No other bytes move within either
integer. The verification key keeps its own 66-byte encoding.

**Serialize** starts with the canonical components $C(R)$ and $S(s)$.
Set bit 1 of the first byte of $C(R)$ to the first byte of $S(s)$.
Append bytes 1 through 65 of $S(s)$ to the resulting 66 bytes.

**ParseSignature** requires exactly 131 bytes. Given the first byte
`h`, reject if `h & 0x7c != 0`. Restore the two components using
zero-based, half-open ranges.

```text
C(R) = (h & 0x81)       || wire[1:66]
S(s) = ((h >> 1) & 1)   || wire[66:131]
```

Check that the point is finite and on the curve with $x<p$ and that
$s<n$. Never reduce a wire value. The [Go decoder](../../../internal/curve/compact.go)
clears only bit 1 and lets the packed point parser reject any reserved
bits. Verification hashes the original $C(R)$. Hashing the first 66
wire bytes would include a bit of the response in the challenge.

Only final signatures use this layout. An adaptor pre-signature and a
MuSig2 public nonce pair each remain 132 bytes. A partial signature
still takes 66 bytes. Packing does not change the hash input. Applications
must agree on this encoding before exchanging signatures. The public
parser rejects the old 132-byte form even for an identical transcript.

[Compact.lean](../../../lean/Compact.lean) proves both round trips,
uniqueness, verifier equivalence and completeness for accepted signatures.
The [Schnorr security proof](../verification/vcvio.md#compact-signing-replies)
also covers callers who choose later requests based on compact replies.

## Schnorr and batch verification

**Sign** keeps the actual secret and nonce. For 32 auxiliary bytes
(default zero), compute

$$
\begin{aligned}
P &= dG, \quad w=S(d)\oplus D(66,\text{schnorr/aux},\mathrm{aux}),\\
k &= H(\text{schnorr/nonce},w,C(P),m), \quad R=kG,\\
e &= \mathrm{int}_{\mathrm{be}}(D(32,\text{schnorr/challenge},C(R),C(P),m)),\\
s &= (k+ed)\bmod n.
\end{aligned}
$$

Reject zero $d$ or $k$. Self-verify, then serialize the [compact pair](#final-signature-encoding).
**Verify** parses canonical points and a scalar and checks $sG=R+eP$.
The [Go verifier](../../../internal/curve/schnorr.go) reconstructs
$sG-eP$ and compares its canonical encoding to the supplied bytes.

The signer below returns the expanded pair. Apply [`Compact.encode`](../../../lean/Compact.lean)
to produce the 131-byte final signature.

```lean
def shortChallenge (s : Profile) (parts : List Bytes) :=
  num (derive s 32 "schnorr/challenge" parts) % (2^256)

def schnorr (s : Profile) (d : Nat) (msg aux : Bytes) : Bytes :=
  let pk := pointBytesOf d
  let k := hash s "schnorr/nonce" [maskSecret s d aux,pk,msg]
  let r := pointBytesOf k
  let e := shortChallenge s [r,pk,msg]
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
$Q_0=\sum_i a_iP_i$ and reject infinity.

### Applying aggregate key tweaks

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

### Generating a pair with a known roster

**NonceGen** uses 32 fresh random bytes, $S(d_i)$, $C(P_i)$, $L$ and
$C(Q)$, in order. When the 32-byte message is known, append it and
use $H$ with `musig/nonce1` and `musig/nonce2`. Otherwise omit the
message and use `musig/pre/nonce1` and `musig/pre/nonce2`.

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

### Completing the signing round

In every mode reject either zero nonce scalar. Publish
$C(U_i)\Vert C(V_i)$ for $U_i=u_iG$ and $V_i=v_iG$.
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
the public key. The [short challenge](../verification/musig-short.md) only affects $e$.
The weights $a_i$, binding factor $b$ and nonces remain full-width.
So does the product $ea_i \bmod n$ in a partial verification.

**Sign and PartialSigVerify** use the original individual keys and
weights. The final key $Q$ already enters both $b$ and $e$.

$$
s_i=(u_i+bv_i+ea_id_i)\bmod n,\qquad
s_iG=U_i+bV_i+e(a_iP_i).
$$

**PartialSigAgg** verifies each share. Together the shares account
for $R+eQ_0$. The combiner adds $eT$ exactly once.

$$
s=\left(\sum_i s_i+eT\right)\bmod n,\qquad
sG=R+eQ_0+eTG=R+eQ.
$$

Verify $C(R)\Vert S(s)$ under $Q$ before compact serialization. The public
offset needs no extra signature bytes. The [mixed vector](../../../testdata/masked521/compact131/tweaked.txt)
uses keys $3G,5G$, tweaks 7 and 11, and the message 1 encoded in 32
bytes. Alice reserves early with test seed 12. Bob uses seed 13 and
knows the message. Both seeds are 32-byte big-endian integers for
testing only. The correction is $18e\bmod n$.

The [checked Lean model](../../../lean/MuSigExtensions.lean) and
[scalar oracle](../../../lean/Packed.lean) independently generate the
[vector](../../../testdata/masked521/compact131/tweaked.txt). Run `./lean/check.sh`
to replay both. Run `go test -count=1 -run TestSessionVectors .` at
[`88cba29`](https://github.com/Roasbeef/libp521/blob/88cba2909059b9b554085a8a4d6020663c1f728e/protocols_test.go)
for the matching Go sessions. The current signer uses the
[Waystone vector](../../../testdata/waystone/tweaked.txt).

<details><summary>Lean proofs of the share and aggregate equations</summary>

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

[aggregate_verified](../../../lean/Coordinates.lean) sums the verified
equations for arbitrary roster lengths. The [two-party oracle](../../../lean/Packed.lean)
knows both scalars. The Go sessions exchange only commitments and shares.

</details>

## Adaptor signatures

**PreSign** substitutes `schnorr/adaptor/nonce` with fields
$(w,C(P),C(T),m)$ for the ordinary nonce derivation. For $T=tG$,
use $R=kG+T$ with the same Schnorr challenge as the final signature.
Reject zero $k$, infinity and $R=T$. Keep pre-signatures and signatures
in distinct types. The former keeps the full 132-byte encoding.
The final signature uses 131 bytes.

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
transcripts. The [expanded vectors](../../../testdata/masked521/) and
[compact signatures](../../../testdata/masked521/compact131/) cover the HD
tree, Schnorr, all three nonce modes, additive tweaks and both adaptor
parities. Go also tests invalid encodings and flipped parity. The [theorems](../../../lean/PackedProofs.lean)
cover the codec and group equations. They do not prove the entire
transcript, the Go implementation or unforgeability.

[Goose](../../../lean-goose/README.md) checks the translated parsing,
hashing, HD derivation, Schnorr, batch and MuSig2 paths. The
[inventory](../verification/coverage.md) lists the individual contracts
and the adaptor functions. The [VCVio experiments](../verification/vcvio.md#packed-points)
use packed keys and nonces. The [x-only proofs](https://github.com/Roasbeef/libp521/tree/514e95eb571c7954e773dbfc6953d51299dde70a) can be replayed
at the draft 1 revision.

The [HD exposure game](../verification/vcvio.md#which-paths-can-a-watcher-follow)
lets a watcher reuse public children. The [HD vector](../../../testdata/masked521/hd.txt)
includes `m/7'` and follows `42/17` from the private and public sides.
For private disclosures the first edge from the master must be hardened.
Envelope metadata is outside the game.

In the [reservation game](../verification/vcvio.md#what-if-alice-publishes-first)
a peer can choose the roster and tweaks after publication. Only a released
share spends freshness for the final key and message. A failed signing
attempt still consumes that session. The replay result recovers the
aggregate scalar. [Isolating one signer](../verification/musig2-security.md)
currently requires a designated final roster and separate weight inputs.
The public reduction covers zero signing requests. Extending it to the
live signing game remains open.

The [adaptor game](../verification/adaptor-security.md#what-if-the-player-can-request-signatures)
allows adaptive requests. Its discrete-log bound requires the final
signature to retain the challenge nonce. Different nonces and external
framing of signatures and pre-signatures remain open.
See [security proof gaps](../open-questions.md#security-proof-gaps)
for the outstanding work and issue links.
