# HD derivation over P-521, draft 1

| Proposal | P521-HD |
|---|---|
| Status | Experimental local draft, unnumbered |
| Type | Specification |
| Version | 1 |
| Required profile | [libp521/v1 with SHAKE256](expansion.md) |

## Abstract

This experimental variant of [BIP 32](https://bips.dev/32/) uses
[the shared encodings](expansion.md). Each private node (d,c) has a
corresponding public node (dG,c). Both retain the same 64-byte chain
code c. The sign of the point matters. Negating a parent before adding
a tweak would generally produce a different child.

## Motivation

A wallet needs the same child public key whether it starts from a
private parent or its public counterpart. The 64 bytes produced by one
HMAC-SHA512 invocation cannot hold even a full-width P-521 scalar, let
alone an independent chain code. This proposal defines the derivation
function and a provisional binary format for exporting a node.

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
T&=F(\text{libp521/v1})\parallel F(\text{SHAKE256})\parallel F(t)\\
 &\quad\parallel\mathrm{U64}(L)\parallel F(x_1)\parallel\cdots\parallel F(x_m),\\
D(L,t,\mathbf{x})&=\mathrm{SHAKE256}(T,8L).
\end{aligned}
$$

```lean
def frame (a : Bytes) := be 8 a.size ++ a

def derive (s : Profile) (size : Nat) (label : String) (parts : List Bytes) : Bytes :=
  let header := frame (text "libp521/v1") ++ frame (text s.id) ++ frame (text label) ++ be 8 size
  s.expand (parts.foldl (fun acc a => acc ++ frame a) header) size
```

Absorb T once and squeeze exactly L bytes. The length is also in T,
so calling D twice for shorter outputs changes the transcript. A
single SHA512 digest only supplies 512 bits. We reduce 98 bytes
(784 bits) for a full-width scalar. With uniform input the statistical
distance from uniform is at most n/2⁷⁸⁴ < 2⁻²⁶³. Expansion does not
increase the entropy of a seed.

### Splitting the stream

Use a single 162-byte expansion for each root or child. The half-open
ranges below count from zero. Retain all 64 chain-code bytes, including
any leading zeros.

$$
\begin{aligned}
B&=D(162,t,\mathbf{x}),\\
\mathrm{Split}(t,\mathbf{x})&=(\mathrm{INT}(B[0:98])\bmod n,\ B[98:162]).
\end{aligned}
$$

```lean
def split (s : Profile) (label : String) (parts : List Bytes) : Nat × Bytes :=
  let buf := derive s 162 label parts
  (num (buf.extract 0 98) % n, buf.extract 98 162)
```

### Master key generation

Choose a seed of 32 through 64 bytes from a cryptographic random source.
The input is the raw seed, without mnemonic text or hex encoding.
Reject lengths outside that interval. Compute

$$
(d,c)=\mathrm{Split}(\text{hd/master},\mathrm{seed}).
$$

```lean
def master (s : Profile) (seed : Bytes) : Option (Nat × Bytes) := do
  guard (32 ≤ seed.size ∧ seed.size ≤ 64)
  let (d,c) := split s "hd/master" [seed]
  guard (d ≠ 0)
  return (d,c)
```

Fail if d = 0. Otherwise the extended private root is m = (d,c).
For a newly generated wallet, a caller may start again with a fresh seed.
Restoring an existing seed must report failure without changing the seed.

### Neutering and key extraction

Call $N(m)$ the public root $M$. Neutering an already
public node returns the same public data. Preserve the depth, parent
fingerprint and child number. Extract a signing secret only from a
private node. Extract a verification key from either node using the full
point. Converting to x-only form belongs at the signature boundary.

$$
N(d,c)=(dG,c),\qquad N(P,c)=(P,c).
$$

```lean
def compressed (k : Nat) : Bytes :=
  let q := base k
  #[2+(q.y%2).toUInt8] ++ be 66 q.x

def neuter (node : Nat × Bytes) := (compressed node.1, node.2)
```

### Private child derivation, CKDpriv

Given a valid private node (d,c) and a U32 child index i, use exactly one
of the following transcripts. Indices below 2³¹ are normal. The high bit
selects hardened derivation and remains set in U32(i).

$$
\begin{aligned}
I&=\mathrm{U32}(i),\\
(t,c')&=\begin{cases}
\mathrm{Split}(\text{hd/normal},c,C(dG),I)&i<2^{31}\\
\mathrm{Split}(\text{hd/hardened},c,S(d),I)&i\ge 2^{31},
\end{cases}\\
d'&=(d+t)\bmod n.\quad\text{Reject if } d'=0.
\end{aligned}
$$

```lean
def child (s : Profile) (parent : Nat × Bytes) (i : Nat) : Nat × Bytes :=
  let hard := i ≥ 2^31
  let data := if hard then be 66 parent.1 else compressed parent.1
  let label := if hard then "hd/hardened" else "hd/normal"
  let (t,c) := split s label [parent.2,data,be 4 i]
  ((parent.1+t)%n,c)

def privateChild (s : Profile) (node : Nat × Bytes) (i : Nat) :
    Option (Nat × Bytes) := do
  guard (i < 2^32)
  let out := child s node i
  guard (out.1 ≠ 0)
  return out
```

There is no 00 prefix on S(d) inside the hardened transcript. The tag
distinguishes these two cases. The padding byte used for storage below
is outside the scalar. A zero tweak is valid. A wide input at least n
is reduced before addition. Never substitute another index on failure.

### Public child derivation, CKDpub

Given (P,c), validate P and reject i ≥ 2³¹ before expansion. Compute

$$
\begin{aligned}
(t,c')&=\mathrm{Split}(\text{hd/normal},c,C(P),\mathrm{U32}(i)),\\
P'&=P+tG.\quad\text{Reject if }P'=\mathcal O.
\end{aligned}
$$

```lean
def publicChild (s : Profile) (node : Bytes × Bytes) (i : Nat) :
    Option (Bytes × Bytes) := do
  guard (i < 2^31)
  let q ← unpack node.1
  let (t,c) := split s "hd/normal" [node.2,node.1,be 4 i]
  let r := plus [q,base t]
  guard (r.z ≠ 0)
  return (pack r,c)
```

A private parent can derive a public child by applying N after CKDpriv,
including for a hardened index. A public parent cannot recover a private
child. For a normal index $i$, both paths use the same transcript
and chain code, so $N(\mathrm{CKDpriv}(m,i))=\mathrm{CKDpub}(N(m),i)$.

**Public derivation theorem.** For a common tweak, the private and
public operations give the same point. This includes a zero result
on the private side paired with infinity on the public side.

$$
((d+t)\bmod n)G=dG+tG.
$$

### Paths and wallet branches

Apply child operations from left to right. A component j is a decimal
integer in [0,2³¹). A trailing apostrophe adds 2³¹. An empty path keeps
the initial node. Abort at the first failed component and report that
index. Never wrap an index or change a hardened component to normal.

For example, m/7'/42 applies indices 0x80000007 and 0x0000002a. The
watch-only wallet can start at N(m/7') and derive 42. It cannot start at
M and derive 7'. A wallet could reserve m/a'/0/j for receiving and
m/a'/1/j for change, with a the account number. This is an example
layout. No Bitcoin address or script policy is assigned by this draft.

$$
M_0=M,\qquad M_j=\mathrm{CKD}(M_{j-1},i_j).
$$

```lean
def walk {α : Type} (step : α → Nat → Option α) (root : α) :
    List Nat → Except Nat α
  | [] => .ok root
  | i :: rest => match step root i with
    | none => .error i
    | some next => walk step next rest
```

### Key identifiers and parent fingerprints

For either kind of node obtain $P$. The fingerprint is the first four
bytes of the 32-byte identifier. It identifies a candidate parent by
public key only. It omits the chain code. Collisions are possible, so
match the full expected node or rederive the child before trusting a
claimed relationship. A fingerprint is neither an address nor proof of
origin.

$$
\mathrm{fp}(P)=D(32,\text{hd/id},C(P))[0:4].
$$

```lean
def fingerprint (s : Profile) (key : Bytes) :=
  (derive s 32 "hd/id" [key]).extract 0 4
```

### Provisional binary extended keys

Concatenate the fields in increasing offset order. Offsets start at
zero. The 147 bytes encode a single node. No text prefix, network,
checksum, encryption or authentication is implied.

| Offset | Bytes | Meaning |
|---:|---:|---|
| 0 | 4 | ASCII `P521`, hex 50 35 32 31 |
| 4 | 1 | Format version 01 |
| 5 | 1 | Expansion profile 01 for libp521/v1 SHAKE256 |
| 6 | 1 | Kind 00 for private, 01 for public |
| 7 | 1 | Depth, zero at the root |
| 8 | 4 | Parent fingerprint, four zero bytes at the root |
| 12 | 4 | U32(i), four zero bytes at the root |
| 16 | 64 | Chain code |
| 80 | 67 | Hex 00 followed by S(d) for private, C(P) for public |

For each child increment depth by one, record the parent's fingerprint
and copy the complete index. Deriving a child of a depth-255 node cannot
produce a serializable envelope. Report overflow instead of wrapping.
The bare derivation functions do not carry a depth counter.

On import require exactly 147 bytes. Check magic, version, profile and
kind before parsing the key. Reject nonzero parent metadata at depth
zero. At positive depth, index zero and an all-zero fingerprint are
possible. For private data check the padding byte and 1 ≤ d < n. For
public data decode the compressed point above. Preserve the profile for
all descendants. A public node can have a hardened child number if it
was neutered after derivation. Protect private exports like the seed.

$$
\begin{aligned}
A&=\text{P521}\parallel\mathtt{01}\parallel\mathtt{01}\parallel\mathrm{kind}\parallel\mathrm{depth},\\
E&=A\parallel F_{\mathrm{parent}}\parallel\mathrm{U32}(i)\parallel c\parallel K,\\
K&=\begin{cases}\mathtt{00}\parallel S(d)&\mathrm{kind}=0\\C(P)&\mathrm{kind}=1.\end{cases}
\end{aligned}
$$

```lean
def readNode (raw : Bytes) : Option (Nat × Bytes × Nat × Bytes × Bytes) := do
  guard (raw.size = 147 ∧ raw.extract 0 6 = text "P521" ++ #[1,1])
  let kind := raw[6]!
  let depth := raw[7]!.toNat
  let parent := raw.extract 8 12
  let i := num (raw.extract 12 16)
  guard (depth ≠ 0 ∨ (parent = be 4 0 ∧ i = 0))
  let key := raw.extract 80 147
  if kind = 0 then
    guard (key[0]! = 0 ∧ 0 < num key ∧ num key < n)
  else
    guard (kind = 1)
    let _ ← unpack key
  return (depth,parent,i,raw.extract 16 80,key)

def writeNode (depth : Nat) (parent : Bytes) (i : Nat) (chain key : Bytes) :
    Option Bytes := do
  guard (depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 67)
  let kind : UInt8 := if key[0]! = 0 then 0 else 1
  let raw := text "P521" ++ #[1,1,kind,depth.toUInt8] ++ parent ++ be 4 i ++ chain ++ key
  let _ ← readNode raw
  return raw
```

### Worked example

For the 64 bytes 00,01,…,3f and the master tag, the framed input has
131 bytes. Its 8-byte output-length field ends in a2. The 162-byte
SHAKE256 output is

    86d082aa5a324812d9771e48cc21c584df54871ec2cefdded98e3da8c8c0c53f
    883a01104f5e15158937ab629940007510afbb42332b5d9132c82183134b4551
    02de811dcd960a8b156804e65cc335e926b537202ad39c4b6eca67d5ce209223
    c432f66ccd3b2f82bf89c4c7d0c023a4ca11a64d54a81c58164730407250b504
    617b5a37313dac4957da36b0d1db811553b1ed8d023ac1ea1c14073605d21d84
    2905

Reducing the first 98 bytes gives the following 66-byte master scalar.

    01b8fb2f619bacb455a61161777c3cd44c7e95df04a04ead44759128872a0406
    4924243265c8d99a1dae68efefefcc3feeb849a86e90809413cace7c59e9b163
    964e

The remaining bytes are the chain code. The master fingerprint is
`0b3dd7c2`. The [full transcript](../../../testdata/hd.txt) includes
both envelopes at m, m/7' and m/7'/42, with the framed input, stream,
reduced scalar and identifier at each step. In child records the
`.scalar` value is the tweak, before addition to the parent.

## Rationale

Split uses one length-bound expansion. The 98-byte prefix supplies a
wide integer for reduction, and the 64-byte suffix is carried forward
unchanged. Splitting a 64-byte digest in half as in BIP 32 would limit
the tweak to 256 bits. The [expansion rules](expansion.md) bound the
bias of the wider reduction assuming uniform input.

For a normal child both parties hash exactly the same compressed point.
If we took the even lift instead, a parent with odd y would contribute
−P on the public side while the private side added the tweak to d.
A zero tweak leaves the point unchanged but the derived chain code still
governs the next step. Returning an error at the requested index lets a
wallet record any decision to advance.

## Compatibility and security considerations

This tree has distinct roots, chain codes and derivation transcripts.
Do not read or write these nodes as BIP 32 xpub or xprv strings.
Keep normal child secrets private even when the parent is watch-only.
The normal tweak can be computed from the public node, so disclosure
of a child secret also exposes its parent secret. Use a hardened
boundary where this relationship is unacceptable.

## Open questions

* Should a future HKDF-SHA512 profile put the chain code in Extract
  salt or Expand info? Normal derivation must remain computable by a
  watch-only wallet. Both sides need identical framing and block order.
* Should the provisional format retain a four-byte fingerprint? Which
  checksummed text encoding and network conventions should wallets use?
* Should applications require a minimum seed entropy separately from
  the encoded length constraint?

## Reference implementation and tests

[bip32](../../../bip32/extendedkey.go) implements the derivation tree.
The [test encoder](../../../bip32/extendedkey_test.go) and
[Lean vectors](../../../lean/Vectors.lean) exercise the provisional
envelope. The exported package has no import, export or path parser.
[Spec.lean](../../../lean/Spec.lean) computes successful private paths.
[public_derivation](../../../lean/Group.lean) proves agreement given
the same tweak. It does not prove the Go transcript construction.
Replay the master, hardened and normal nodes with
`go test -run TestOracle .` and the [vector instructions](vectors.md).

## Proofs

Each block comes from the linked Lean module. The group statements
apply to mathematical points. They do not establish that the Go or
executable Lean byte decoders implement those points.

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
<summary>Agreement of public and private derivation</summary>

[Group.lean](../../../lean/Group.lean)

```lean
theorem public_derivation (d t : Nat) :
    ((d+t)%n) • generator = d • generator + t • generator :=
  hd_agreement generator generator_annihilated d t
```

</details>
