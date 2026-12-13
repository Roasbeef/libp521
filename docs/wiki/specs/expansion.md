# Expansion and encodings, draft 2

All three drafts use [secp521r1](../curves/secp521r1.md). A profile
consists of an identifier and a function `expand(transcript, length)`.
The first profile uses the ASCII identifier `SHAKE256` and
[FIPS 202](https://csrc.nist.gov/pubs/fips/202/final) SHAKE256. The
length argument counts bytes. Profile selection is out of band and fixed
for the entire protocol, including every generation of an HD tree.

Write U64 and U32 for unsigned big-endian encodings. For a byte string x,
F(x) = U64(len(x)) || x. Text within quotes denotes ASCII without a NUL.
For L output bytes, a purpose tag t and an ordered sequence of inputs,
D(L,t,...) expands the following transcript.

    F("libp521/v2") || F(profileID) || F(t) || U64(L) ||
    F(input1) || ... || F(inputN)

Each length must fit its encoding. An empty field contributes eight zero
bytes. Omitting it changes the transcript. Including L separates a 66-byte
request from the first 66 bytes of a 130-byte request.

The [Go transcript proof](../../../lean-goose/Expand.lean) matches the
bytes passed to the callback against [`derive`](../../../lean/Spec.lean).
It assumes the callback implements the chosen expansion primitive for
the requested size. Verifying the SHAKE256 implementation remains open.

## Why 66 bytes?

The scalar hash $H(t,\ldots)$ reads $D(66,t,\ldots)$ as an unsigned
big-endian integer and reduces it modulo $n$. For HD derivation the
same rule applies to the first 66 bytes of a 130-byte expansion.
Keep all seven bits above bit 520. A wire decoder rejects oversized
values and never uses this reduction.

Write $d=2^{521}-n$. For this particular order we have

$$
M=2^{528}=128n+r,\qquad r=128d<n.
$$

A uniform draw assigns 129 preimages to each residue below $r$ and
128 to every other residue. The exact total variation distance from
uniform is $\delta=r(n-r)/(nM)$. The [VCVio calculation](../../../lean-vcv/P521WideChallenge.lean)
gives $2^{-263}<\delta<2^{-262}$, versus $2^{-266}<\delta<2^{-265}$
for the earlier 98-byte draw. These bounds apply to one fresh uniform
answer. Each protocol proof accounts for the number of replacements
in its game. Expanding a seed cannot increase its entropy.

The [Go reducer](../../../internal/curve/expand.go) writes the draw as
$x=l+2^{521}h$ with $h<128$. It computes $l+hd$ with five multiply-adds
and a scalar addition. Even the largest sum is below $2n$, so one
masked subtraction suffices. The [Goose proof](../../../lean-goose/Wide.lean)
covers every input, including zero and leading zero bytes.

## Compatibility

The version string separates this draft from the [frozen v1 examples](../../../testdata/v1).
Wallets must retain the profile with their seed backups. Changing versions
changes the tree, signing transcripts and MuSig2 sessions. Don't mix
versions within a session or reuse nonce material across versions.
The proposed HD envelope uses format 02 and SHAKE256 identifier 01.

## Wire encodings

Write S(d) and X(P) for 66-byte big-endian encodings of a scalar and
an affine x coordinate. C(P) is one byte (02 for even y or 03 for odd y)
followed by X(P). Reject any incorrect length, scalar ≥ n, coordinate ≥ p,
unknown prefix, point off the curve or encoding of infinity. Secret keys
also exclude zero. Decoding never reduces. A protocol failure returns no
result and never silently changes the message, index or profile.

## Open choice of primitive

Should all domains use SHAKE256? A second candidate is
[HKDF with SHA-512](https://www.rfc-editor.org/rfc/rfc5869).
One HMAC output is 64 bytes, so Expand would need two blocks for H and
three for the 130-byte HD split. A candidate profile still has to specify
Extract salt, input key material and Expand info. In particular, an HD
chain code is available to xpub holders. Which inputs should be keys in
that setting? Should public challenges use the same construction as
secret derivation? Compare implementation availability, proof obligations
and measured costs before assigning another profile ID. Changing the
primitive changes keys and signatures. No HKDF profile is specified here.

[Go framing](../../../internal/curve/expand.go) · [Lean profile and framing](../../../lean/Spec.lean) ·
[Lean SHAKE256](../../../lean/Shake.lean) · [Protocol index](../concepts/protocols.md)
