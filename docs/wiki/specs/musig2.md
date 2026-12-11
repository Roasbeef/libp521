# Two-round MuSig2 over P-521, draft 1

| Proposal | P521-MuSig2 |
|---|---|
| Status | Experimental local draft, unnumbered |
| Type | Specification |
| Version | 1 |
| Required profile | [libp521/v1 with SHAKE256](expansion.md) |

## Abstract

This experimental subset of [BIP 327](https://bips.dev/327/) uses
[the shared encodings](expansion.md) and produces an ordinary
[Schnorr signature](schnorr.md). It requires distinct keys, fixes the
message before round one, omits key tweaks and aborts on aggregate
infinity. These restrictions and transcript changes need independent
review. We make no claim that the BIP 327 security argument carries over.

## Motivation

A set of signers wants a single signature accepted by the same P-521
verifier as an individual signature. We agree on an ordered roster
before generating nonces. Binding the message at this point means
signers cannot publish nonce pairs before learning what they will sign.

## Specification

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

To lift x with a given parity, reject x ≥ p. Compute u = x³ − 3x + b
modulo p and y = u^(2^519) modulo p. Reject if y² mod p differs from
u. If necessary replace y by −y mod p to match the requested parity.
Reject an impossible parity, any unknown prefix or wrong input length.
Reject infinity wherever a point encoding is required. Never reduce a
received encoding to make it fit.

### Expanding the hash output

Use [SHAKE256](https://csrc.nist.gov/pubs/fips/202/final) as an
extendable-output function. All lengths below count bytes. Quoted text
is ASCII without a terminator. The operator || concatenates bytes. Frame
each field separately, even an empty field. Reject lengths that do not
fit U64.

    F(x) = U64(len(x)) || x
    T = F("libp521/v1") || F("SHAKE256") || F(tag) || U64(L)
        || F(input₁) || ... || F(inputₘ)
    D(L,tag,input₁,...,inputₘ) = SHAKE256(T, 8·L output bits)

Absorb T once and squeeze exactly L bytes. The length is also in T,
so calling D twice for shorter outputs changes the transcript. A
single SHA512 digest only supplies 512 bits. We reduce 98 bytes
(784 bits) for a full-width scalar. With uniform input the statistical
distance from uniform is at most n/2⁷⁸⁴ < 2⁻²⁶³. Expansion does not
increase the entropy of a seed.

For scalar hashes use H(tag,...) = INT(D(98,tag,...)) mod n. The
reduction applies only to locally expanded bytes. The profile is fixed
for every step of the protocol.

### Inputs and ordering

Each signer holds a distinct scalar 1 ≤ dᵢ < n and publishes Pᵢ = dᵢG
as C(Pᵢ). The ordered list has at least two entries. Either agree on
that list directly or sort all compressed encodings lexicographically
by unsigned byte value before assigning positions. Indices below start
at one. All signers must agree on the same message bytes, list order
and profile. Reject failed point decodings. Use full points even when
two signers have the same x coordinate and opposite parity.

### Roster

Take two or more distinct compressed points Pᵢ in signer order. Compute
L = D(64,"musig/list",C(P₁) || ... || C(Pₘ)). The second signer has
coefficient one. Every other signer has coefficient
H("musig/weight",L,C(Pᵢ)). Reject zero coefficients. Compute Q = Σ aᵢPᵢ.
Reject infinity. If Q has odd y, negate Q and every coefficient. Use the
adjusted coefficients below. Each signer verifies that its own dᵢG is
the point at its index.

The list hash takes the entire concatenation as **one** framed input.
Each weight hash takes L and C(Pᵢ) as **two** framed inputs. Negating
the aggregate changes aᵢ to (n−aᵢ) mod n, including the coefficient
that started at one. The individual compressed points stay unchanged.

### Round one

Each invocation requires 32 fresh unpredictable bytes fᵢ. Never reuse
this input with the same key. For j in {1,2}, compute

    kᵢⱼ = H(tagⱼ,fᵢ,S(dᵢ),C(Pᵢ),L,X(Q),message)
    Rᵢⱼ = kᵢⱼ G

The tags are "musig/nonce1" and "musig/nonce2". Abort on zero. Publish
C(Rᵢ₁) || C(Rᵢ₂). Keep both scalars private. The Go caller supplies the
freshness input. The single-use closure prevents a second call on the
same state. It cannot prevent a caller from recreating the same state
with repeated randomness.

### Round two

Consume the nonce state before validating the roster of nonce pairs.
Reject the wrong count, malformed points or a substituted local pair.
Compute U = Σ Rᵢ₁ and V = Σ Rᵢ₂. Reject infinity for either sum.

    b = H("musig/binding",C(U),C(V),X(Q),message)
    T = U + bV

Reject infinite T. Let h be 1 if T has even y and -1 otherwise.
Set R = hT and e = H("schnorr/challenge",X(R),X(Q),message).
Each signer returns S(zᵢ) only after checking the following equation.

    zᵢ = h(kᵢ₁ + b kᵢ₂) + e aᵢ dᵢ   mod n
    zᵢ G = h(Rᵢ₁ + b Rᵢ₂) + e aᵢ Pᵢ

### Partial verification and combination

Given the complete ordered nonce pairs and public keys, recompute
the adjusted coefficients, Q, U, V, b, h, R and e. For position i
parse exactly 66 bytes as a scalar zᵢ < n. Check the share equation
above using the two original commitments from that position. Zero is a
permitted share if the equation holds. Reject any failure. A peer share
must never replace the local share.

After all shares pass, compute

    z = (Σ zᵢ) mod n
    sig = X(R) || S(z)
    Q′ = lift(INT(X(Q)),even)
    e′ = H("schnorr/challenge",sig[0:66],X(Q),message)
    W = zG − e′Q′

Reject unless W is finite, y(W) is even and X(W) equals the first
66 signature bytes. Return the 132-byte signature only on success.
For independent verification of a received signature, first check the
aggregate x-only key is 66 bytes, the signature is 132 bytes, the
nonce coordinate is below p and the response below n. Then apply the
same lift and final equation with the received bytes.

[Go](../../../internal/curve/musig.go) · [Lean two-party oracle](../../../lean/Spec.lean) ·
[Vectors](vectors.md)

### Registration and failure

A nonce pair occupies 134 bytes and a share occupies 66. Parse each
point and scalar using the shared canonical decoders. Reject duplicate
nonce pairs, missing participants and extra contributions. Match each
share to its signer and nonce pair. Abort if any verification equation
fails. Never return an aggregate from a subset of the roster.

The [Go session](../../../schnorr/musig2/session.go) accepts a 32-byte
message. It registers peers in roster order, skipping the local signer.
The underlying equations admit arbitrary byte strings. A caller with a
different message length must agree on a digest outside the Go session.
The first Sign attempt consumes the pair even on message mismatch.
Registration errors before signing do not themselves call Sign.

## Worked two-party example

The Lean examples below are excerpts from the executable
[Spec.lean](../../../lean/Spec.lean) in namespace P521.Spec. They
illustrate successful inputs. The rejection rules in this proposal
also apply. In the excerpts, `be size x` writes a fixed-width integer,
`num` reads it, `base d` computes dG, and `shake` selects SHAKE256.

```lean
def derive (s : Profile) (size : Nat) (label : String) (parts : List Bytes) : Bytes :=
  let header := frame (text "libp521/v1") ++ frame (text s.id) ++ frame (text label) ++ be 8 size
  s.expand (parts.foldl (fun acc a => acc ++ frame a) header) size

def hash (s : Profile) (label : String) (parts : List Bytes) :=
  num (derive s 98 label parts) % n
```

The oracle below knows both private scalars d and f. It can compute
the aggregate point as (w·d + f)G before normalizing parity. Likewise
it computes the scalar sums u and v before multiplying by G. A real
peer receives only public points and signed responses from the other
participants. Never send a secret or a nonce scalar to an aggregator.

Here `compressed k` means C(kG), `signed x y` negates x modulo n for
odd y, and `response k e d` computes (k+e·d) mod n. The local name
`c` denotes the binding coefficient b above.

```lean
def musigPair (s : Profile) (d f : Nat) (m seedA seedB : Bytes) :
    List (String × Bytes) :=
  let a := compressed d
  let b := compressed f
  let l := derive s 64 "musig/list" [a ++ b]
  let w := hash s "musig/weight" [l,a]
  let q := base ((w*d+f)%n)
  let pk := be 66 q.x
  let nonce := fun (i : String) (seed : Bytes) (x : Nat) (key : Bytes) =>
    hash s ("musig/nonce" ++ i) [seed,be 66 x,key,l,pk,m]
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
  let z := share a1 a2 (w*d%n)
  let z' := share b1 b2 f
  [("aggregate",pk), ("nonceA",compressed a1 ++ compressed a2),
   ("nonceB",compressed b1 ++ compressed b2), ("shareA",be 66 z),
   ("shareB",be 66 z'), ("combined",rx ++ be 66 ((z+z')%n))]
```

Use scalars 3 and 5 in that order. Encode the message integer 1 and
freshness integers 8 and 9 as three 32-byte big-endian strings. These
small values are test fixtures. The aggregate x coordinate is

    013af0e713d9f37501088db4747cff4e35bc2b4a98e87a10b9089dbb146ae869
    b7fc699ffbf2cecc814bc523d86190a2bfc18724d18c4874d3dc1a1c710485a2
    f2f5

The signature is

    01c48285d4479f7dbed7f6dd41557e6c08da189f6f3a6c75bc57df7d0d3ee383
    cd444a0113fb759f118b8afec8f7056d390b88b79dcf4533ebf96e285e22bc87
    462900f4dfbb1fe34b898d89be758a3aebac2d80e57b4f65978c77344a0ac536
    f15d1d6723ef84b72e7b93d8d6f6ea9e52b49fca6550febf4330c78bddb8611b
    e3b8f03b

The [session transcript](../../../testdata/session.txt) also contains
both nonce pairs and shares. A second example in the
[short-message transcript](../../../testdata/shake256.txt) exercises
the same formulas on the seven bytes of ASCII `libp521`.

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

## Open questions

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
`go test -run 'TestSessionVectors|TestThreeSigners' .` for the
[two-party transcript](vectors.md) and three-party state transitions.
