# Expansion and encodings, draft 6

The [HD](hd.md), [Schnorr](schnorr.md) and [MuSig2](musig2.md)
drafts use the same point encoding and length-bound hash input.
See [draft 1](expansion-v1.md) for the earlier transcript.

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

    F("libp521/v6") || F(profileID) || F(t) || U64(L) ||
    F(input1) || ... || F(inputN)

Each length must fit its encoding. An empty field contributes eight zero
bytes. Omitting it changes the transcript. Including L separates a 66-byte
request from the first 66 bytes of a 130-byte request.

The [Go transcript proof](../../../lean-goose/Expand.lean) matches the
bytes passed to the callback against [`derive`](../../../lean/Spec.lean).
It assumes the callback implements the chosen expansion primitive for
the requested size. Verifying the SHAKE256 implementation remains open.

## Which bytes become scalars?

* For a secret nonce, a key weight or a nonce binding, clear the top
  seven bits of the first byte of the 66-byte draw. Interpret the result
  as a big-endian integer. To store the canonical scalar, subtract $n$
  once if needed. Do not resample. Each protocol specifies when zero
  causes failure.
* For HD derivation request 130 bytes. Use the first 66 as above
  and the last 64 as the chain code.
* For the Schnorr challenge read exactly 32 bytes. Every possible
  answer is below $n$.
* For the auxiliary XOR mask keep all 66 bytes. The mask is a
  byte string.

See [the counting argument](packed.md#why-66-bytes) for the bias of
reduction and [the challenge proof](../verification/schnorr-short.md)
for the separate 256-bit draw.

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
