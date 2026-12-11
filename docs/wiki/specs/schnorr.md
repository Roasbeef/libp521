# X-only Schnorr over P-521, draft 1

| Proposal | P521-Schnorr |
|---|---|
| Status | Experimental local draft, unnumbered |
| Type | Specification |
| Version | 1 |
| Required profile | [libp521/v1 with SHAKE256](expansion.md) |

## Abstract

This experimental variant of [BIP 340](https://bips.dev/340/) uses
[the shared encoding and expansion rules](expansion.md). A public key is
X(P). A signature is X(R) || S(z), 132 bytes. Messages are arbitrary byte
strings. In the following equations scalar operations are modulo n.

## Motivation

A verifier needs one byte-level rule for both single-party and aggregate
signatures. We retain the even-y convention and the equation zG = R + eP.
The curve, scalar width and transcript change together. The same message
bytes must reach both the nonce and challenge calculations.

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

### Public key generation

Take a 66-byte secret encoding sk. Reject an incorrect length or an
integer d outside [1,n). Compute P = dG and return pk = X(P).
There are two secret representatives d and n−d for the same public key.
Both sign with the representative whose public point has even y.
A verifier recovers that point by lifting INT(pk) with even parity.
A compressed key has an extra byte and cannot be supplied as pk.

### Default signing algorithm

Inputs are sk, arbitrary message bytes m and exactly 32 auxiliary bytes
aux. Reject invalid input lengths. Applications that omit aux in the Go
API select 32 zero bytes. No implicit message prehash, text encoding or
padding is applied. XOR below operates on two 66-byte strings.

    d₀ = INT(sk)
    fail unless 1 ≤ d₀ < n
    P = d₀G
    d = d₀ if y(P) is even, otherwise n−d₀
    pk = X(P)
    t = S(d) XOR D(66,"schnorr/aux",aux)
    k₀ = H("schnorr/nonce",t,pk,m)
    fail if k₀ = 0
    R = k₀G
    k = k₀ if y(R) is even, otherwise n−k₀
    r = X(R)
    e = H("schnorr/challenge",r,pk,m)
    z = (k + e·d) mod n
    sig = r || S(z)
    fail unless Verify(pk,m,sig) accepts
    return sig

The mask consumes 528 output bits. Each scalar hash consumes 784.
Do not substitute the prefix of one longer squeeze for the auxiliary
mask. The two tags and output lengths are part of their inputs.

The following example computes the successful signing path. Here
`signed` uses the original y coordinate to choose the scalar. Its
reduction also maps a zero input to zero. The signer must still reject
a zero secret or nonce before returning any bytes.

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
```

### Verification

Verify(pk,m,sig) returns false on any decoding failure. All offsets
start at zero. A signature is a raw concatenation with no DER wrapper,
recovery byte or hash-type suffix.

    require len(pk) = 66 and len(sig) = 132
    P = lift(INT(pk),even)
    r = sig[0:66]
    z = INT(sig[66:132])
    reject if INT(r) ≥ p or z ≥ n
    e = H("schnorr/challenge",r,pk,m)
    Q = zG − eP
    reject if Q = O or y(Q) is odd
    accept exactly when X(Q) = r

A zero response is permitted. Test infinity before extracting affine
coordinates. Parsing a pair of in-range integers alone never establishes
signature validity. Verify does not require aux or the signing nonce.

### Why verification recovers the nonce

Let Pₑ be the even lift of pk. After key normalization dG = Pₑ.
Likewise kG has even y and x coordinate INT(r). The order of G is n,
so reducing z does not change zG. Substitution gives
zG − ePₑ = kG + e(dG) − ePₑ = kG. Rejecting odd y disambiguates
the other lift of the same x coordinate.

### Worked example

Use sk = S(3), aux = 31 zero bytes followed by 04 and the seven
message bytes `6c696270353231` (ASCII `libp521`). The public key is

    01a73d352443de29195dd91d6a64b5959479b52a6e5b123d9ab9e5ad7a112d7a
    8dd1ad3f164a3a4832051da6bd16b59fe21baeb490862c32ea05a5919d2ede37
    ad7d

The resulting signature is

    0086964b2081eda54d6a4cf113ba6a79d33bec816257d45922c75d9b4b4e0b83
    15fa3a1dbe006f54091ef96921f9a651a52965734762db634e56292682935674
    9c41015b41c49c8df5382492452386419d510bee0be42ef1f06cda982d05991c
    2cc2b65e3fcc7ddb2f06247850f7a236338f9694c8cf3b9f557e75ba965f13c7
    760a9042

Verification accepts this tuple and rejects it with the empty message.
Prepending a zero byte preserves the integer, but Verify rejects the
resulting 67-byte public key.

### Randomized batch verification

Reject an empty batch. For a singleton, return Verify without reading
randomness. For two or more items, fix every equation before drawing
coefficients. For each item, enforce the same lengths and bounds as
Verify, compute P and e as above and set R = lift(INT(r),even). Reject
the entire batch if either lift fails. The even lift encodes the same
parity condition that Verify checks on the reconstructed point.

    a[0] = 1
    for i = 1 through count − 1:
        b = read exactly 66 fresh independent random bytes
        b[0] = b[0] AND 0x01
        a[i] = INT(b)
        fail with an error unless 1 ≤ a[i] < n
    s = (Σ a[i] z[i]) mod n
    accept exactly when sG = Σ (a[i] R[i] + ((a[i] e[i]) mod n) P[i])

Use a cryptographic random source independent of the submitter.
A missing source or failed read is an error. Never substitute a fixed
coefficient. Masking gives a uniform 521-bit integer, and conditioning
on successful sampling gives a uniform nonzero scalar. This profile
draws directly from the verifier's source for each additional item.
[BIP 340](https://bips.dev/340/#batch-verification) describes expanding
a seed derived from the batch.

Write Eᵢ = zᵢG − Rᵢ − eᵢPᵢ. The test accepts when Σ aᵢEᵢ = O.
If only the first residual is nonzero, the test always rejects.
Otherwise fix every coefficient except one with i > 0 and Eᵢ ≠ O.
Since Eᵢ has prime order n, at most one of the n − 1 possible values
can give O. For any fixed invalid batch, the chance of acceptance is
therefore at most 1/(n − 1) given successful independent uniform draws.

[Batch.lean](../../../lean/Batch.lean) proves the residual identity,
completeness and uniqueness of a cancelling coefficient. The probability
argument assumes the sampling conditions above. See the
[Go example and benchmarks](../implementation/batch.md).

## Rationale

Negating d when P has odd y preserves its x coordinate and gives both
sides the same representative. The second normalization does the same
for R. The challenge includes the public key so a change of key changes
the challenge transcript. It also commits to the exact message length
through the shared framing.

D produces a 66-byte mask for the secret encoding. H produces a 98-byte
integer before reduction for both the nonce and challenge. A single
SHA512 digest would leave part of the scalar range unreachable. The mask
is never decoded as a scalar. The verifier checks r against p and z
against n, which differ even though both encodings occupy 66 bytes.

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

## Open questions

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
