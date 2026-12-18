# HD derivation over P-521

**P521-HD · Draft 6 · Experimental, unnumbered.** This adapts
[BIP 32](https://bips.dev/32/) for the `libp521/v6` profile.
The [original draft](hd-v1.md) uses a different transcript.
The profiles are incompatible, even when two values have the same length.

## Abstract

An extended private key $(d,c)$ and the corresponding public key
$(dG,c)$ share a 64-byte chain code. A wallet and its watch-only
counterpart must derive the same normal child. Both include the
parent's actual parity. Negating a parent changes its descendants.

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

### Splitting the stream

A single SHA-512 result is shorter than a P-521 secret. Here every
derivation expands one framed transcript to 130 bytes. Split it at
byte 66. Apply the 521-bit rule only to the left side. Keep the
remaining 64 bytes intact, including any leading zeros. Do not issue a separate 66-byte request.

$$
I=D(130,tag,\ldots),\qquad t=(\mathrm{int}(I[0:66])\bmod 2^{521})\bmod n,\qquad c'=I[66:130].
$$

```lean
def split (s : Profile) (label : String) (parts : List Bytes) : Nat × Bytes :=
  let buf := derive s 130 label parts
  (num (buf.extract 0 66) % 2^521 % n, buf.extract 66 130)
```

### Master key generation

**MasterKeyGen** accepts a seed of 32 through 64 bytes. Split
`hd/master` with the seed as the only field. Return $(t,c')$.
Fail if $t=0$.

```lean
def master (s : Profile) (seed : Bytes) : Option (Nat × Bytes) := do
  guard (32 ≤ seed.size ∧ seed.size ≤ 64)
  let (d,c) := split s "hd/master" [seed]
  guard (d ≠ 0)
  return (d,c)
```

### Neutering and key extraction

**Neuter** maps $(d,c)$ to $(dG,c)$. Extract the first component to
obtain the signing or verification key. The reference model uses SEC
compression internally for a watch-only node. The transcript and
envelope always use $C(P)$.

```lean
def neuter (node : Nat × Bytes) := (compressed node.1, node.2)
```

### CKDpriv

Encode the child index $i$ as an unsigned four-byte integer. Reject
any index outside that range. With $P=dG$, obtain $(t,c')$ by splitting
the stream selected below.

| Index | Tag | Fields in order |
|---|---|---|
| $0\le i<2^{31}$ | `hd/normal` | $c,C(P),\mathrm{U32}(i)$ |
| $2^{31}\le i<2^{32}$ | `hd/hardened` | $c,S(d),\mathrm{U32}(i)$ |

Return $((d+t)\bmod n,c')$. Fail if the resulting secret is zero.
A zero tweak is allowed.

```lean
def child (s : Profile) (parent : Nat × Bytes) (i : Nat) : Nat × Bytes :=
  let hard := i ≥ 2^31
  let data := if hard then be 66 parent.1 else pack (base parent.1)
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

### CKDpub

A public parent can only use the normal row. Return $(P+tG,c')$.
Reject infinity. Neutering the private child gives the same result.

$$
((d+t)\bmod n)G=P+tG.
$$

```lean
def publicChild (s : Profile) (node : Bytes × Bytes) (i : Nat) :
    Option (Bytes × Bytes) := do
  guard (i < 2^31)
  let q ← unpackSEC node.1
  let (t,c) := split s "hd/normal" [node.2,pack q,be 4 i]
  let r := plus [q,base t]
  guard (r.z ≠ 0)
  return (sec r,c)
```

### Paths and wallet branches

To derive a hardened public child from a private node, run CKDpriv
and then Neuter. Public derivation never yields a private key.
Walk the path from left to right. Report the first failing index
without skipping to a sibling.

```lean
def walk {α : Type} (step : α → Nat → Option α) (root : α) :
    List Nat → Except Nat α
  | [] => .ok root
  | i :: rest => match step root i with
    | none => .error i
    | some next => walk step next rest
```

### Key identifiers and parent fingerprints

Use $D(32,\text{hd/id},C(P))$ as the identifier. Its first four bytes
are a lookup hint. A match does not authenticate a parent.

```lean
def fingerprint (s : Profile) (key : Bytes) :=
  (derive s 32 "hd/id" [key]).extract 0 4
```

### Provisional binary extended keys

The layout below is a proposal. Go does not yet export an envelope
codec. Reject any other length, unknown field value or invalid key.
The root has depth, fingerprint and child index zero.

| Offsets, end excluded | Bytes |
|---|---|
| 0–6 | ASCII `P521`, version `06`, profile `01` |
| 6–8 | Kind `00` private or `01` public, then one-byte depth |
| 8–12 | Parent fingerprint |
| 12–16 | Child index |
| 16–80 | Chain code |
| 80–146 | $S(d)$ or $C(P)$ as selected by the kind |

```lean
def readNode (raw : Bytes) : Option (UInt8 × Nat × Bytes × Nat × Bytes × Bytes) := do
  guard (raw.size = 146 ∧ raw.extract 0 6 = text "P521" ++ #[6,1])
  let kind := raw[6]!
  let depth := raw[7]!.toNat
  let parent := raw.extract 8 12
  let i := num (raw.extract 12 16)
  guard (depth ≠ 0 ∨ (parent = be 4 0 ∧ i = 0))
  let key := raw.extract 80 146
  if kind = 0 then
    guard (0 < num key ∧ num key < n)
  else
    guard (kind = 1)
    let _ ← unpack key
  return (kind,depth,parent,i,raw.extract 16 80,key)

def writeNode (kind : UInt8) (depth : Nat) (parent : Bytes) (i : Nat) (chain key : Bytes) :
    Option Bytes := do
  guard (depth < 256 ∧ parent.size = 4 ∧ i < 2^32 ∧ chain.size = 64 ∧ key.size = 66)
  let raw := text "P521" ++ #[6,1,kind,depth.toUInt8] ++ parent ++ be 4 i ++ chain ++ key
  let _ ← readNode raw
  return raw
```

### Worked example

In the [HD transcript](../../../testdata/masked521/hd.txt), start with
the seed `00` through `3f`. Derive `m/7'` privately and neuter it.
Follow `42/17` from both parents and compare the keys and chain codes.
[Go tests](../../../bip32/extendedkey_test.go) check both branches.

## Compatibility and security considerations

Keep the original profile with every seed backup. A different domain
produces a different wallet. A parent extended public key exposes a
normal tweak, so disclosing a normal child secret also exposes the
parent secret by subtraction. Use hardened boundaries accordingly.

## Open questions

Which text encoding and checksum should wrap the envelope? Which
profile identifiers should wallets include in their backups?

## Proofs

Run `./lean/check.sh` to compare the excerpts against their Lean
sources and regenerate the transcripts. The group equations hold for
either parity. They establish correctness under their hypotheses.
See the [security experiments](../verification/vcvio.md) for the
separate probability bounds.

<details>
<summary>Read the Lean proofs</summary>

```lean
theorem normal_child (s : Profile) (d i : Nat) (chain : Bytes) (hi : i < 2^31) :
    let t := (Packed.split s "hd/normal" [chain, pointBytesOf d, be 4 i]).1
    (Packed.child s (d, chain) i).1 • generator = d • generator + t • generator := by
  simp only [Packed.child, ite_eq_right (Nat.not_le.mpr hi)]
  exact public_derivation _ _
```

```lean
theorem node_roundtrip (kind : UInt8) (depth : Nat) (parent : Bytes) (i : Nat) (chain key raw : Bytes)
    (written : writeNode kind depth parent i chain key = some raw) :
    raw.size = 146 ∧ readNode raw = some (kind,depth,parent,i,chain,key) := by
  unfold writeNode at written
  obtain ⟨_,shape,rest⟩ := Option.bind_eq_some_iff.mp written
  simp only [guard] at shape
  split at shape
  · rename_i good
    obtain ⟨hd,hp,hi,hc,hk⟩ := good
    obtain ⟨v,parsed,wire⟩ := Option.bind_eq_some_iff.mp rest
    have eq := Option.some.inj wire
    subst raw
    obtain ⟨len,_,tag,d,p,j,c,k⟩ := fields depth i kind parent chain key hd hp hi hc hk
    have values := read_fields _ v parsed
    rw [tag,d,p,j,c,k] at values
    exact ⟨len,parsed.trans (congrArg some values)⟩
  · contradiction
```

</details>
