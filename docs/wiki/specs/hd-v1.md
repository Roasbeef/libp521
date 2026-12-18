# HD derivation over P-521, draft 1

> **Draft 1.** The default Go implementation now follows the [packed points and 256-bit challenge in draft 6](packed.md).

| Proposal | P521-HD |
|---|---|
| Status | Experimental local draft, unnumbered |
| Type | Specification |
| Version | 1 |
| Required profile | [libp521/v1 with SHAKE256](expansion-v1.md) |

## Abstract

This experimental variant of [BIP 32](https://bips.dev/32/) uses
[the shared encodings](expansion-v1.md). Each private node $(k,c)$ has a
corresponding public node $(K,c)$ with $K=kG$. Both retain the same
64-byte chain code $c$. The sign of the point matters. Negating a parent before adding
a tweak would generally produce a different child.

## Motivation

A wallet needs the same child public key whether it starts from a
private parent or its public counterpart. The 64 bytes produced by one
HMAC-SHA512 invocation cannot hold even a full-width P-521 scalar, let
alone an independent chain code. This proposal defines the derivation
function and a provisional binary format for exporting a node.

## Key derivation at a glance

| [BIP 32](https://bips.dev/32/#specification-key-derivation) operation | Result | Lean |
|---|---|---|
| [Master key generation](#master-key-generation) | Extended private root $m$ | `master` |
| [`N`](#neutering-and-key-extraction) | Corresponding extended public key | `neuter` |
| [`CKDpriv`](#ckdpriv) | Private child, normal or hardened | `privateChild` |
| [`CKDpub`](#ckdpub) | Public child, normal only | `publicChild` |
| [Private parent to public child](#private-parent-to-public-child) | Public child, normal or hardened | `privateChild` then `neuter` |
| [The key tree](#paths-and-wallet-branches) | Descendant at a path | `walk` |
| [Key identifiers](#key-identifiers-and-parent-fingerprints) | Four-byte parent fingerprint | `fingerprint` |
| [Serialization format](#provisional-binary-extended-keys) | Provisional 147-byte envelope | `writeNode`, `readNode` |

A wallet holding $m$ can derive $m/7'/42$. A watch-only wallet can
derive the same public key if it starts at $N(m/7')$. The hardened
step is why handing it $M=N(m)$ alone would be insufficient.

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

### Extended keys

Write $(k_{\mathrm{par}},c_{\mathrm{par}})$ for an extended private
parent and $(K_{\mathrm{par}},c_{\mathrm{par}})$ for its public
counterpart. Here $K_{\mathrm{par}}=\mathrm{point}(k_{\mathrm{par}})$.
Use subscript $i$ for the child at index $i$. The chain code is
always 64 bytes. Keep the full public point throughout derivation.
The Lean excerpts use `d` for the same private scalar denoted by $k$ here.

| BIP 32 notation | P-521 operation |
|---|---|
| `point(k)` | $kG$ |
| `ser32(i)` | $\mathrm{U32}(i)$, including the hardened bit |
| `serP(K)` | $C(K)$, a 67-byte compressed point |
| `ser256(k)` counterpart | $S(k)$, a 66-byte scalar |
| `parse256(IL)` counterpart | $\mathrm{INT}(I_L)\bmod n$ on the 98-byte expansion prefix |

The last row applies only to newly expanded bytes. Importing an
encoded private key always requires a canonical scalar in $[1,n)$.

### Splitting the stream

BIP 32 splits a 64-byte HMAC result into $I_L$ and $I_R$. Here
`Split(tag, parts)` makes one 162-byte expansion. The left part
supplies the scalar and the right part becomes the new chain code.
Keep all leading zeros. The ranges are half-open and start at zero.

$$
\begin{aligned}
I&=D(162,\mathrm{tag},\mathbf{x}),\\
I_L&=I[0:98], & I_R&=I[98:162],\\
\mathrm{Split}(\mathrm{tag},\mathbf{x})&=(\mathrm{INT}(I_L)\bmod n,I_R).
\end{aligned}
$$

```lean
def split (s : Profile) (label : String) (parts : List Bytes) : Nat × Bytes :=
  let buf := derive s 162 label parts
  (num (buf.extract 0 98) % n, buf.extract 98 162)
```

### Master key generation

**Seed → $m=(k,c)$.** The [Go entry point](../../../bip32/extendedkey.go)
is `NewMaster(seed)`. Choose 32 through 64 bytes from a cryptographic
random source. Supply the raw seed bytes without mnemonic text or
hex encoding.
Reject lengths outside that interval. Compute

$$
(k,c)=\mathrm{Split}(\text{hd/master},\mathrm{seed}).
$$

```lean
def master (s : Profile) (seed : Bytes) : Option (Nat × Bytes) := do
  guard (32 ≤ seed.size ∧ seed.size ≤ 64)
  let (d,c) := split s "hd/master" [seed]
  guard (d ≠ 0)
  return (d,c)
```

Fail if $k=0$. Otherwise return $m=(k,c)$.
For a newly generated wallet, a caller may start again with a fresh seed.
Restoring an existing seed must report failure without changing the seed.

The [Go constructor](../../../lean-goose/MasterWire.lean) tests the
encoded scalar against 66 zero bytes. The draft tests the number
before encoding it. The tests agree because reduction gives $0\le k<n$
and 66 bytes can represent every such value.

```lean
def masterTrace (sp : Profile) (seed : Bytes) (result : Option (Bytes × Bytes)) : Prop :=
  if 32 ≤ seed.size ∧ seed.size ≤ 64 then
    ∃ d chain : Bytes,
      let node := split sp "hd/master" [seed]
      d = be 66 node.1 ∧ chain = node.2 ∧
        result = if d = Array.replicate 66 (0 : UInt8) then none else some (d,chain)
  else result = none
```

### Neutering and key extraction

**`N((k, c))` → $(K,c)$.** Compute $K=kG$ and retain the chain code.
Call $N(m)$ the public root $M$. Neutering an already
public node returns the same public data. Preserve the depth, parent
fingerprint and child number. Extract a signing secret only from a
private node. Extract a verification key from either node using the full
point. Converting to x-only form belongs at the signature boundary.

$$
N(k,c)=(kG,c),\qquad N(K,c)=(K,c).
$$

```lean
def compressed (k : Nat) : Bytes :=
  let q := base k
  #[2+(q.y%2).toUInt8] ++ be 66 q.x

def neuter (node : Nat × Bytes) := (compressed node.1, node.2)
```

### CKDpriv

**Private parent → private child.** `CKDpriv((k_par, c_par), i)` returns
$(k_i,c_i)$ or fails. In Go, call `Derive(i)` on a private node.

1. Require $0\le i<2^{32}$. Encode the entire index, including the
   hardened bit, as $j=\mathrm{U32}(i)$.
2. For a normal child, include the compressed parent key. For a
   hardened child, include the parent scalar. Expand once and split.

$$
(t,c_i)=\begin{cases}
\mathrm{Split}(\text{hd/normal},c_{\mathrm{par}},C(K_{\mathrm{par}}),j)&i<2^{31},\\
\mathrm{Split}(\text{hd/hardened},c_{\mathrm{par}},S(k_{\mathrm{par}}),j)&i\ge 2^{31}.
\end{cases}
$$

3. Compute $k_i$ below. Fail if $k_i=0$. Otherwise return the child
   with the chain code from step 2.

$$
k_i=(k_{\mathrm{par}}+t)\bmod n.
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

The hardened transcript omits the 00 prefix on $S(k_{\mathrm{par}})$.
The tag distinguishes the two cases. The padding byte used for storage below
is outside the scalar. A zero tweak is valid. A wide input at least n
is reduced before addition. Never substitute another index on failure.

### CKDpub

**Public parent → public child.** `CKDpub((K_par, c_par), i)` returns
$(K_i,c_i)$ or fails. In Go, call `Derive(i)` on a public node.

1. Validate $K_{\mathrm{par}}$ and require $0\le i<2^{31}$. A hardened
   index fails before expansion.
2. Use exactly the normal transcript from `CKDpriv` and add $tG$.

$$
\begin{aligned}
(t,c_i)&=\mathrm{Split}(\text{hd/normal},c_{\mathrm{par}},C(K_{\mathrm{par}}),\mathrm{U32}(i)),\\
K_i&=K_{\mathrm{par}}+tG.
\end{aligned}
$$

3. Fail if $K_i=\mathcal O$. Otherwise return $(K_i,c_i)$.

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

**Watch-only inputs.** The [decoder proof](../../../lean/PublicAll.lean)
starts with the supplied 67 bytes. For a normal index, a successful
decode identifies a finite curve point $K$. Since $G$ generates the
group, some $1\le k<n$ satisfies $K=kG$. The proof uses existence
only. A watch-only wallet never needs to compute $k$.

An invalid prefix, a coordinate $x\ge p$, or an $x$ with no lift
fails public derivation. Go rejects an all-zero key first. For any other
key a zero prefix selects private derivation. The public Go rule
therefore takes a nonzero prefix. The draft's `publicChild` always expects a public encoding.

### Private parent to public child

For any valid index, derive the private child and then neuter it.
For a normal index the wallet can instead neuter the parent first.
Both paths use the same $I_L$ and $I_R$, so the points and chain
codes agree.

$$
N(\mathrm{CKDpriv}(m,i))=\mathrm{CKDpub}(N(m),i),\qquad 0\le i<2^{31}.
$$

For a hardened child only the left side is defined. In Lean, apply
`neuter` to the successful result of `privateChild`.

**Public derivation theorem.** For a common tweak, the private and
public operations give the same point. This includes a zero result
on the private side paired with infinity on the public side.

$$
((k_{\mathrm{par}}+t)\bmod n)G=K_{\mathrm{par}}+tG.
$$

### Public parent to private child

There is no such derivation. A watch-only wallet can compute a normal
child's tweak and public key. It lacks the parent scalar needed to
compute the child scalar.

### Paths and wallet branches

Use `CKDpriv` for a private root and `CKDpub` for a public root.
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
A_0=\mathrm{root},\qquad A_j=\mathrm{CKD}(A_{j-1},i_j).
$$

```lean
def walk {α : Type} (step : α → Nat → Option α) (root : α) :
    List Nat → Except Nat α
  | [] => .ok root
  | i :: rest => match step root i with
    | none => .error i
    | some next => walk step next rest
```

**From a seed to a private child.** Let $P$ contain 32-bit indices,
including any hardened steps. Evaluate `master` once and apply
`privateChild` in order until a call fails or the path ends.

$$
\mathrm{Result}(\mathrm{seed},P) =
\begin{cases}
\bot & \text{if master generation or any step fails},\\
(S(k),c) & \text{if the walk ends at } (k,c).
\end{cases}
$$

[The path theorem](../../../lean/MasterWalk.lean) gives this result
for the sequence of constructor and child traces. The Go caller
chooses each index and stops on the first error. The theorem compares
the final bytes and drops the index carried by the draft's error.

**Agreement along a normal path.** Let $P$ be a list of normal
indices. Starting from a valid private node $m$, both walks produce
the same compressed public key and chain code, or both fail.

$$
N(\mathrm{CKDpriv}^{*}(m,P))=\mathrm{CKDpub}^{*}(N(m),P),
\qquad N(\bot)=\bot.
$$

The [path proof](../../../lean/HDPath.lean) uses the byte traces for
each step. It compares results after forgetting the error index.
The [executable proof](../../../lean/DraftHD.lean) keeps the index.
Both algorithms return the same first failing index, even if later
steps would have succeeded with a different parent.

**Watch-only account.** Let $A$ be any private path that succeeds,
possibly including hardened steps. Let $B$ contain only normal indices.
A wallet may give a watch-only device $N(m/A)$. The device obtains the
same result as the wallet for every such branch.

$$
\mathrm{CKDpub}^{*}(N(m/A), B) = N(m/(A \parallel B)).
$$

Here $\parallel$ concatenates paths. Both sides include the chain
code, and a failed branch yields $\bot$. The
[account theorem](../../../lean/AccountPath.lean) takes the seed,
the successful prefix and the two branch traces. It uses the draft's
neutering function at the handoff.

### Key identifiers and parent fingerprints

For either kind of node obtain $K$. The fingerprint is the first four
bytes of the 32-byte identifier. It identifies a candidate parent by
public key only. It omits the chain code. Collisions are possible, so
match the full expected node or rederive the child before trusting a
claimed relationship. A fingerprint is neither an address nor proof of
origin.

$$
\mathrm{fp}(K)=D(32,\text{hd/id},C(K))[0:4].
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
| 80 | 67 | Hex 00 followed by $S(k)$ for private, $C(K)$ for public |

For each child increment depth by one, record the parent's fingerprint
and copy the complete index. Deriving a child of a depth-255 node cannot
produce a serializable envelope. Report overflow instead of wrapping.
The bare derivation functions do not carry a depth counter.

On import require exactly 147 bytes. Check magic, version, profile and
kind before parsing the key. Reject nonzero parent metadata at depth
zero. At positive depth, index zero and an all-zero fingerprint are
possible. For private data check the padding byte and $1 \le k < n$. For
public data decode the compressed point above. Preserve the profile for
all descendants. A public node can have a hardened child number if it
was neutered after derivation. Protect private exports like the seed.

$$
\begin{aligned}
A&=\text{P521}\parallel\mathtt{01}\parallel\mathtt{01}\parallel\mathrm{kind}\parallel\mathrm{depth},\\
E&=A\parallel F_{\mathrm{parent}}\parallel\mathrm{U32}(i)\parallel c\parallel \mathrm{keydata},\\
\mathrm{keydata}&=\begin{cases}\mathtt{00}\parallel S(k)&\mathrm{kind}=0\\C(K)&\mathrm{kind}=1.\end{cases}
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

A successful export must recover the same depth, parent fingerprint,
index, chain code and key. Checking only that the parser accepts the
result would miss a serializer that swapped two fields. The
[envelope proof](../../../lean/Envelope.lean) also checks exactly
when export succeeds. Conversely, importing and then exporting an
accepted encoding must reproduce all 147 bytes. A private key starts
with zero and a public key with 02 or 03, so the key data alone
recovers the kind. These statements apply to the draft codec.

```lean
def nodeValid (depth : Nat) (parent : Bytes) (i : Nat) (chain key : Bytes) : Prop :=
  depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 67 ∧
  (depth ≠ 0 ∨ (parent = be 4 0 ∧ i = 0)) ∧
  (if key[0]! = 0 then 0 < num key ∧ num key < n else (unpack key).isSome)
```

<details>
<summary>Lean proofs of export validity and field recovery</summary>

```lean
private theorem field_at (before field after : Bytes) (i j : Nat)
    (start : before.size = i) (stop : i + field.size = j) :
    (before ++ field ++ after).extract i j = field := by
  subst i j
  rw [Array.extract_append,Array.size_append,Nat.sub_self,Array.extract_append_right]
  simp

private theorem fields (depth i : Nat) (kind : UInt8) (parent chain key : Bytes)
    (hd : depth < 256) (hp : parent.size = 4) (hi : i < 2^32)
    (hc : chain.size = 64) (hk : key.size = 67) :
    let raw := text "P521" ++ #[1,1,kind,depth.toUInt8] ++ parent ++ be 4 i ++ chain ++ key
    raw.size = 147 ∧ raw.extract 0 6 = text "P521" ++ #[1,1] ∧
    raw[6]! = kind ∧ raw[7]!.toNat = depth ∧ raw.extract 8 12 = parent ∧
    num (raw.extract 12 16) = i ∧ raw.extract 16 80 = chain ∧ raw.extract 80 147 = key := by
  let a := text "P521" ++ #[1,1,kind,depth.toUInt8]
  have ha : a.size = 8 := rfl
  have hb : (be 4 i).size = 4 := by simp [be]
  change (a ++ parent ++ be 4 i ++ chain ++ key).size = _ ∧ _
  refine ⟨by simp [ha,hp,hb,hc,hk],?_,?_,?_,?_,?_,?_,?_⟩
  · change (a ++ parent ++ be 4 i ++ chain ++ key).extract 0 6 = _
    simp only [Array.extract_append,Array.size_append,ha,hp,hb,hc]
    simp
    rfl
  · change (a ++ parent ++ be 4 i ++ chain ++ key)[6]! = _
    rw [getElem!_pos _ _ (by simp [ha,hp,hb,hc,hk])]
    repeat rw [Array.getElem_append_left (by simp [ha,hp,hb,hc])]
    rfl
  · change (a ++ parent ++ be 4 i ++ chain ++ key)[7]!.toNat = _
    rw [getElem!_pos _ _ (by simp [ha,hp,hb,hc,hk])]
    repeat rw [Array.getElem_append_left (by simp [ha,hp,hb,hc])]
    change depth % 256 = depth
    exact Nat.mod_eq_of_lt hd
  · rw [Array.append_assoc,Array.append_assoc]
    exact field_at a parent _ _ _ ha (by omega)
  · rw [Array.append_assoc,field_at _ (be 4 i) _ _ _ (by simp [hp]; rfl) (by omega)]
    exact Triple.num_be 4 i hi
  · exact field_at (a ++ parent ++ be 4 i) chain key _ _ (by simp [ha,hp,hb]) (by omega)
  · have last := field_at (a ++ parent ++ be 4 i ++ chain) key #[] 80 147
      (by simp [ha,hp,hb,hc]) (by omega)
    rw [Array.append_empty] at last
    exact last

private theorem read_fields (raw : Bytes) (value : Nat × Bytes × Nat × Bytes × Bytes)
    (ok : readNode raw = some value) :
    value = (raw[7]!.toNat,raw.extract 8 12,num (raw.extract 12 16),
      raw.extract 16 80,raw.extract 80 147) := by
  unfold readNode at ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact (Option.some.inj h).symm
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    exact (Option.some.inj h).symm

-- Only a successful import can complete an export. Check that the
-- decoded values are the fields supplied by the caller, in order.
theorem node_roundtrip (depth : Nat) (parent : Bytes) (i : Nat) (chain key raw : Bytes)
    (written : writeNode depth parent i chain key = some raw) :
    raw.size = 147 ∧ readNode raw = some (depth,parent,i,chain,key) := by
  unfold writeNode at written
  obtain ⟨_,shape,rest⟩ := Option.bind_eq_some_iff.mp written
  simp only [guard] at shape
  split at shape
  · rename_i good
    obtain ⟨hd,hp,hi,hc,hk⟩ := good
    obtain ⟨v,parsed,wire⟩ := Option.bind_eq_some_iff.mp rest
    have eq := Option.some.inj wire
    subst raw
    let kind : UInt8 := if key[0]! = 0 then 0 else 1
    obtain ⟨len,_,_,d,p,j,c,k⟩ := fields depth i kind parent chain key hd hp hi hc hk
    have values := read_fields _ v parsed
    rw [d,p,j,c,k] at values
    exact ⟨len,parsed.trans (congrArg some values)⟩
  · contradiction

theorem node_export (depth : Nat) (parent : Bytes) (i : Nat) (chain key : Bytes) :
    (writeNode depth parent i chain key).isSome ↔ nodeValid depth parent i chain key := by
  let kind : UInt8 := if key[0]! = 0 then 0 else 1
  let wire := text "P521" ++ #[1,1,kind,depth.toUInt8] ++ parent ++ be 4 i ++ chain ++ key
  have test : (writeNode depth parent i chain key).isSome ↔
      (depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 67) ∧
      (readNode wire).isSome := by
    unfold writeNode
    by_cases shape : depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 67
    · simp only [shape,guard,ite_true,pure,Option.bind_eq_bind,Option.bind_some,true_and]
      change ((readNode wire).bind fun _ => some wire).isSome = true ↔ _
      cases readNode wire <;> simp
    · simp only [guard,shape,false_and]
      simp
  rw [test]
  by_cases shape : depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 67
  · obtain ⟨hd,hp,hi,hc,hk⟩ := shape
    obtain ⟨len,magic,tag,d,p,j,c,k⟩ := fields depth i kind parent chain key hd hp hi hc hk
    unfold readNode wire
    simp only [len,magic,tag,d,p,j,c,k,nodeValid,hd,hp,hi,hc,hk,true_and]
    by_cases root : depth ≠ 0 ∨ (parent = be 4 0 ∧ i = 0)
    · by_cases priv : key[0]! = 0
      · simp [root,kind,priv,guard]
        split <;> simp [*]
      · cases unpack key <;> simp [root,kind,priv,guard]
    · simp [guard,root]
  · exact iff_of_false (fun h => shape h.1) fun h =>
      shape ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
```

</details>

<details>
<summary>Lean proof of canonical import</summary>

```lean
theorem node_canonical (raw : Bytes) (depth : Nat) (parent : Bytes) (i : Nat)
    (chain key : Bytes) (ok : readNode raw = some (depth,parent,i,chain,key)) :
    writeNode depth parent i chain key = some raw := by
  obtain ⟨len,magic,kind⟩ := header _ _ ok
  have parts := read_fields _ _ ok
  simp only [Prod.mk.injEq] at parts
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := parts
  have width : (raw.extract 12 16).size = 4 := by simp [len]
  have idx := num_bound (raw.extract 12 16)
  rw [width] at idx
  have valid : raw[7]!.toNat < 256 ∧ (raw.extract 8 12).size = 4 ∧
      num (raw.extract 12 16) < 2^32 ∧ (raw.extract 16 80).size = 64 ∧
      (raw.extract 80 147).size = 67 :=
    ⟨UInt8.toNat_lt _,by simp [len],idx,by simp [len],by simp [len]⟩
  have fixed : be 4 (num (raw.extract 12 16)) = raw.extract 12 16 := by
    rw [← width,Triple.be_num]
  have head : text "P521" ++ #[(1 : UInt8),1,raw[6]!,raw[7]!] = raw.extract 0 8 := by
    rw [show text "P521" ++ #[(1 : UInt8),1,raw[6]!,raw[7]!] =
      text "P521" ++ #[(1 : UInt8),1] ++ #[raw[6]!] ++ #[raw[7]!] by rfl,← magic,
      one_byte raw 6 (by omega),one_byte raw 7 (by omega),Array.extract_append_extract]
    exact Array.extract_append_extract
  have whole : raw.extract 0 8 ++ raw.extract 8 12 ++ raw.extract 12 16 ++
      raw.extract 16 80 ++ raw.extract 80 147 = raw := by
    rw [Array.extract_append_extract]
    change raw.extract 0 12 ++ _ ++ _ ++ _ = _
    rw [Array.extract_append_extract]
    change raw.extract 0 16 ++ _ ++ _ = _
    rw [Array.extract_append_extract]
    change raw.extract 0 80 ++ _ = _
    rw [Array.extract_append_extract]
    change raw.extract 0 147 = raw
    rw [← len,Array.extract_size]
  unfold writeNode guard
  rw [ite_eq_left valid]
  simp only [Option.pure_def,Option.bind_eq_bind,Option.bind_some,kind,UInt8.ofNat_toNat,
    head,fixed,whole,ok]
```

</details>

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
the tweak to 256 bits. The [expansion rules](expansion-v1.md) bound the
bias of the wider reduction assuming uniform input.

For a normal child both parties hash exactly the same compressed point.
If we took the even lift instead, a parent with odd y would contribute
$-K$ on the public side while the private side added the tweak to $k$.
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

For a fresh uniform 98-byte master prefix independent of the 64-byte
chain code, assume a constructor trace for each prefix, allowing the
profile to vary. [`master_wire_gap`](../../../lean-vcv/MasterExposure.lean)
compares the result for a valid seed length, including rejection, with a uniform
nonzero scalar and the same chain code. Put $M=256^{98}$ and
$r=M\bmod n$. The probability gap for any test of that output is at
most

$$
\frac{r(n-r)}{nM}+\frac{1}{n}.
$$

The [hardened sibling experiment](../verification/vcvio.md#what-if-the-parent-comes-from-newmaster)
accounts for this cost once per master. It assumes a fresh master
draw and excludes seed search and correlated master queries.

The [shared-table experiment](../verification/vcvio.md#can-a-probe-read-the-master-draw)
also lets the strategy query the master address. With a uniform
independent secret seed of $w$ bytes and at most $q$ raw probes in
each reference run, [`shared_hardened`](../../../lean-vcv/MasterShared.lean)
adds at most $q/256^w$ to the bound. The allowed length range alone
doesn't imply that a seed is uniform.

The caller may also choose [paths below those children](../verification/vcvio.md#which-reads-count-as-seed-guesses)
after seeing prior replies. In [`shared_tree`](../../../lean-vcv/TreeExposure.lean),
$k$ counts distinct hardened first indices and $q$ bounds explicit
probes. Once the caller knows a child's private key and chain code,
it can derive any normal or hardened descendant. The proof keeps
these reads in the transcript. Their labels exclude a master query,
so they add nothing to the seed-guessing term. The first edge must
still be hardened.

For a valid seed length, [`master_reject`](../../../lean-vcv/MasterExposure.lean)
gives the exact rejection probability $(Q+1)/M$ under the same
independent-prefix assumption, where $Q=\lfloor M/n\rfloor$.
The $1/n$ above accounts for excluding zero from a uniform scalar.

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
<summary>From the Go seed and child traces to the private walk</summary>

The statements live in `P521.Spec.HD`. The first theorem compares
the encoded root with `master`. The next two connect `derivePath`
to the executable walk and include a failed constructor.

```lean
theorem master_exact (sp : Profile) (seed : Bytes) (out : Option Wire)
    (trace : Triple.masterTrace sp seed out) :
    out = (master sp seed).map (wire (be 66)) ∧
      ∀ node, master sp seed = some node → valid node := by
  unfold Triple.masterTrace at trace
  by_cases size : 32 ≤ seed.size ∧ seed.size ≤ 64
  · rw [ite_eq_left size] at trace
    obtain ⟨d,chain,first,last,result⟩ := trace
    obtain ⟨eq,test⟩ := master_valid sp seed d chain first last
    obtain ⟨scalar,small⟩ := split_tweak _ _ _ _ first
    have enc : be 66 (num d) = d := (congrArg (be 66) scalar).trans first.symm
    have derive : master sp seed = (if num d = 0 then none else some (num d,chain)) := by
      by_cases z : num d = 0 <;> simp [master,guard,size,← eq,z]
    rw [derive,result]
    by_cases zero : d = Array.replicate 66 (0 : UInt8)
    · have z : num d = 0 := by
        by_contra nz
        exact test.mp ⟨small,nz⟩ zero
      rw [ite_eq_left zero,ite_eq_left z]
      simp
    have good := test.mpr zero
    simp [zero,good.2,wire,enc,good]
  rw [ite_eq_right size] at trace
  simp [trace,master,guard,size]

theorem walk_result (sp : Profile) (parent : Node) (path : List Nat)
    (indices : ∀ i ∈ path, i < 2^32) :
    derivePath sp parent path = (Spec.walk (privateChild sp) parent path).toOption := by
  induction path generalizing parent with
  | nil => rfl
  | cons i rest ih =>
    have width := indices i (by simp)
    rw [derivePath,Spec.walk]
    simp only [privateChild,width,guard_true,pure_bind]
    by_cases zero : (child sp parent i).1 = 0
    · simp [guard,zero,Except.toOption]
    simp only [zero,ne_eq,not_false_eq_true,guard_true,pure_bind,ite_false]
    exact ih _ (fun j hj => indices j (by simp [hj]))

theorem master_walk (sp : Profile) (seed : Bytes) (path : List Nat)
    (root out : Option Wire) (indices : ∀ i ∈ path, i < 2^32)
    (start : Triple.masterTrace sp seed root)
    (steps : match root with
      | none => out = none
      | some node => walk (privateStep sp) node path out) :
    out = ((master sp seed).bind fun node =>
      (Spec.walk (privateChild sp) node path).toOption).map (wire (be 66)) := by
  cases root with
  | none =>
    have eq := (master_exact _ _ _ start).1
    cases h : master sp seed with
    | none => exact steps
    | some node => simp [h] at eq
  | some node =>
    rw [master_path sp seed node path out start indices steps]
    simp only [walk_result _ _ _ indices]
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
<summary>Watch-only decoding and public paths</summary>

The first theorem uses the group order. The second compares a normal
child with its public trace. The third handles the SHAKE256 path,
including an empty path and the first failed call.

```lean
theorem finite_scalar (x y : K) (h : curve.Nonsingular x y) :
    ∃ d : Nat, d < n ∧ d ≠ 0 ∧ base d = ⟨x.val,y.val,1⟩ := by
  let _ := Fintype.ofFinite curve.Point
  let f := fun d : Fin n => d.val • generator
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,← Nat.card_eq_fintype_card,
      cofactor_one]
    refine ⟨?_,rfl⟩
    intro a b eq
    apply Fin.ext
    exact nsmul_injOn_Iio_addOrderOf (x := generator)
      (by rw [generator_order]; exact a.isLt) (by rw [generator_order]; exact b.isLt) eq
  obtain ⟨d,eq⟩ := bij.2 (.some x y h)
  change d.val • generator = _ at eq
  refine ⟨d.val,d.isLt,?_,?_⟩
  · intro zero
    rw [zero] at eq
    rw [zero_nsmul] at eq
    exact Point.some_ne_zero _ eq.symm
  rw [base_affine _ d.isLt,eq]
  rfl

theorem public_bytes (sp : Profile) (tag : UInt8) (bs cc : Bytes) (i : Nat)
    (out : Option HD.Wire) (size : bs.size = 66) (low : i < 2^31)
    (trace : Triple.publicTrace sp tag bs cc i out) :
    out = publicChild sp (#[tag] ++ bs,cc) i := by
  by_cases encoded : ∃ d, d < n ∧ d ≠ 0 ∧ compressed d = #[tag] ++ bs
  · obtain ⟨d,small,nz,parent⟩ := encoded
    have result := Triple.publicTrace_exact sp d tag bs cc i out small nz low parent trace
    rw [← parent]
    change out = publicChild sp (neuter (d,cc)) i
    rw [normal_child_exact _ _ _ _ small nz low]
    have width : i < 2^32 := lt_trans low (by decide)
    simp only [privateChild,width,guard_true,pure_bind]
    dsimp only at result
    rw [result]
    by_cases z : (child sp (d,cc) i).1 = 0 <;> simp [guard,z,neuter]
  have invalid := malformed tag bs size encoded
  simp only [publicChild,low,guard_true,pure_bind,invalid]
  obtain ⟨t,chain,_,_,check⟩ := trace
  dsimp only at check
  have lift := Triple.lift_correct (num bs) (tag-2).toNat
  dsimp only at lift
  rw [ite_eq_right] at check
  · exact check
  intro good
  have parsed := good.1
  simp only [lift.1] at parsed
  obtain ⟨v,small,point,bit⟩ := parsed
  have ok := (tag_iff tag).mp (by rw [← bit]; omega)
  have input : num bs = (num bs : K).val := by
    rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt small]
  exact encoded (encoding tag bs size _ v point input ok (bit.trans (parity tag ok)))

theorem public_walk_bytes (parent : HD.Wire) (path : List Nat) (out : Option HD.Wire)
    (width : parent.1.size = 67) (trace : HD.walk (HD.publicStep shake) parent path out) :
    out = (walk (publicChild shake) parent path).toOption := by
  induction path generalizing parent with
  | nil => exact trace
  | cons i tail ih =>
    obtain ⟨next,step,rest⟩ := trace
    rw [walk]
    by_cases low : i < 2^31
    · rw [HD.publicStep,ite_eq_left low] at step
      obtain ⟨tag,bs,raw,child⟩ := step
      have size : bs.size = 66 := by
        rw [raw,Array.size_append] at width
        change 1 + bs.size = 67 at width
        omega
      have eq := public_bytes shake tag bs parent.2 i next size low child
      rw [← raw] at eq
      rw [← eq]
      cases next with
      | none => exact rest
      | some node =>
        obtain ⟨head,body,key,_,len,_⟩ := HD.public_ready _ _ _ _ _ child
        exact ih node (by simp [key,len]) rest
    rw [HD.publicStep,ite_eq_right low] at step
    subst next
    have fail : publicChild shake parent i = none := by
      simp only [publicChild,guard,ite_eq_right low]
      rfl
    rw [fail]
    exact rest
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

<details>
<summary>Private account prefix followed by a watch-only branch</summary>

```lean
theorem account_branches (seed : Bytes) (root account : Wire) (path branch : List Nat)
    (priv pub : Option Wire) (bound : ∀ i ∈ path, i < 2^32)
    (normal : ∀ i ∈ branch, i < 2^31)
    (start : Triple.masterTrace shake seed (some root))
    (steps : walk (privateStep shake) root path (some account))
    (secret : walk (privateStep shake) account branch priv)
    (watch : walk (publicStep shake) (neuter (num account.1,account.2)) branch pub) :
    pub = priv.map (fun node => neuter (num node.1,node.2)) ∧
    pub = ((master shake seed).bind fun node =>
      (Spec.walk (privateChild shake) node (path ++ branch)).toOption).map neuter := by
  obtain ⟨size,_,_,good,_⟩ := account_ready _ _ _ _ start steps
  let parent : Node := (num account.1,account.2)
  have wireEq : wire (be 66) parent = account := by
    simp only [wire,parent,← size,Triple.be_num]
  have privTrace : walk (privateStep shake) (wire (be 66) parent) branch priv :=
    by rw [wireEq]; exact secret
  have agree := neuter_path shake parent branch priv pub good normal privTrace watch
  refine ⟨agree,?_⟩
  have joined : walk (privateStep shake) root (path ++ branch) priv := by
    clear start
    induction path generalizing root with
    | nil =>
      have eq : some account = some root := steps
      rw [← Option.some.inj eq]
      exact secret
    | cons i tail ih =>
      obtain ⟨next,step,rest⟩ := steps
      cases next with
      | none => contradiction
      | some node =>
        exact ⟨some node,step,ih node (fun j hj => bound j (by simp [hj])) rest⟩
  have indices : ∀ i ∈ path ++ branch, i < 2^32 := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact bound i h
    · exact lt_trans (normal i h) (by decide)
  rw [agree,master_path _ _ _ _ _ start indices joined]
  obtain ⟨_,valid⟩ := master_exact _ _ _ start
  cases h : master shake seed with
  | none => rfl
  | some node =>
    change ((derivePath shake node (path ++ branch)).map (wire (be 66))).map
      (fun w => (compressed (num w.1),w.2)) =
        (Spec.walk (privateChild shake) node (path ++ branch)).toOption.map neuter
    rw [← walk_result _ _ _ indices]
    cases done : derivePath shake node (path ++ branch) with
    | none => rfl
    | some child =>
      have small := (path_valid _ _ _ _ (valid _ h) done).1
      simp only [Option.map_some,wire,Triple.num_be 66 child.1 (lt_trans small (by decide))]
      rfl
```

</details>

<details>
<summary>Agreement along a normal path</summary>

[HDPath.lean](../../../lean/HDPath.lean) uses `HD.walk` to relate
successive byte traces. Its optional result keeps the final node.

```lean
theorem neuter_path (sp : Profile) (parent : Node) (path : List Nat)
    (priv pub : Option Wire) (good : valid parent) (normal : ∀ i ∈ path, i < 2^31)
    (secret : walk (privateStep sp) (wire (be 66) parent) path priv)
    (publicTracePath : walk (publicStep sp) (wire compressed parent) path pub) :
    pub = priv.map (fun node => (compressed (num node.1),node.2)) := by
  have indices : ∀ i ∈ path, i < 2^32 := fun i h => lt_trans (normal i h) (by decide)
  rw [private_path _ _ _ _ good indices secret,public_path _ _ _ _ good normal publicTracePath]
  cases done : derivePath sp parent path with
  | none => rfl
  | some node =>
    have small := (path_valid sp parent path node good done).1
    simp only [Option.map_some,wire,num_be 66 node.1 (lt_trans small (by decide))]
```

</details>

<details>
<summary>Agreement on the first failing index</summary>

[DraftHD.lean](../../../lean/DraftHD.lean) applies the executable
`walk` above. Mapping `neuter` over an error preserves its index.

```lean
theorem normal_walk_exact (sp : Profile) (parent : HD.Node) (path : List Nat)
    (good : HD.valid parent) (normal : ∀ i ∈ path, i < 2^31) :
    walk (publicChild sp) (neuter parent) path =
      (walk (privateChild sp) parent path).map neuter := by
  induction path generalizing parent with
  | nil => rfl
  | cons i tail ih =>
    have low := normal i (by simp)
    rw [walk,walk,normal_child_exact sp parent.1 parent.2 i good.1 good.2 low]
    cases step : privateChild sp parent i with
    | none => rfl
    | some next =>
      have valid : HD.valid next := by
        have width : i < 2^32 := lt_trans low (by decide)
        simp only [privateChild,width,guard_true,pure_bind] at step
        unfold guard at step
        split at step
        · rename_i nz
          have eq : child sp parent i = next := Option.some.inj step
          rw [← eq]
          exact ⟨Nat.mod_lt _ prime_n.pos,nz⟩
        contradiction
      exact ih next valid (fun j hj => normal j (by simp [hj]))
```

</details>
