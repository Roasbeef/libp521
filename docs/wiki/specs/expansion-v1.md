# Expansion and encodings, draft 1

> **Draft 1.** The default Go implementation now follows the [packed points and 256-bit challenge in draft 6](packed.md).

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

    F("libp521/v1") || F(profileID) || F(t) || U64(L) ||
    F(input1) || ... || F(inputN)

Each length must fit its encoding. An empty field contributes eight zero
bytes. Omitting it changes the transcript. Including L separates a 66-byte
request from the first 66 bytes of a 98-byte request.

The [Go transcript proof](../../../lean-goose/Expand.lean) matches the
bytes passed to the callback against [`derive`](../../../lean/Spec.lean).
It assumes the callback implements the chosen expansion primitive for
the requested size. Verifying the SHAKE256 implementation remains open.

H(t,...) interprets D(98,t,...) as an unsigned big-endian integer and
reduces it modulo the group order n. There are 784 input bits. For
uniform input the statistical distance from uniform is at most
n / 2⁷⁸⁴ < 2⁻²⁶³. To see this, divide 2⁷⁸⁴ by n. Each residue gets
either the quotient or one more preimage, so its probability differs
from 1/n by at most 1/2⁷⁸⁴. This calculation assumes uniform bytes.
Expanding a seed doesn't increase its entropy.

The [Go reduction proof](../../../lean-goose/Wide.lean) covers every
98-byte input, including zero and strings starting with zero bytes.
The implementation splits the input into a 34-byte prefix $h$ and a
64-byte suffix $l$. A [Montgomery product](../../../internal/curve/mont.go)
computes $2^{512}h \bmod n$ and a modular addition incorporates $l$.
The proof compares the result directly with
[`num`](../../../lean/Spec.lean) modulo n. It assumes nothing about
how the bytes were sampled. The distribution bound above is separate.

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
three for the 162-byte HD split. A candidate profile still has to specify
Extract salt, input key material and Expand info. In particular, an HD
chain code is available to xpub holders. Which inputs should be keys in
that setting? Should public challenges use the same construction as
secret derivation? Compare implementation availability, proof obligations
and measured costs before assigning another profile ID. Changing the
primitive changes keys and signatures. No HKDF profile is specified here.

[Go framing](../../../internal/curve/expand.go) · [Lean profile and framing](../../../lean/Spec.lean) ·
[Lean SHAKE256](../../../lean/Shake.lean) · [Protocol index](../concepts/protocols.md)
