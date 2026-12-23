# Waystone signing on P-521

This branch targets the Schnorr draft at `f16ea7ab`. A wallet still
derives the same child key. What changes when the wallet hands the key
to a signer?

## One key, two encodings

Take a child with private scalar $d = 3$. The wallet writes 65 zero
bytes followed by `03`. The signer exports the same key as `10`, 64
zero bytes and `03`. Both fit in 66 bytes. The signer decodes the key
before masking it, so the XOR uses the wallet's raw integer bytes.

| Value | First byte | Remaining bytes |
|---|---|---|
| Raw private scalar | `00` or `01` | Low 520 bits of $d$ |
| Schnorr private key | `10` or `14` | Low 520 bits of $d$ |
| Schnorr public key or nonce point | `08` through `0b` | Low 520 bits of $x$ |
| Final signature | `18` through `1f` | Low 520 bits of $x(R)$, then low 520 bits of $s$ |

The first byte is hexadecimal. Its low three bits carry $x$'s high bit,
$y$ parity and the scalar's high bit, in that order. Bits 3 and 4
indicate whether a point and a scalar are present. The top three bits
are zero. A zero response is a possible scalar encoding. A zero secret
is invalid. Both lifts of $x=0$ are finite. Neither has an all-zero
encoding.

Use [schnorr.ParsePrivateKey and SerializePrivateKey](../../../schnorr/signature.go)
for the typed private format and `schnorr.ParsePubKey` and
`schnorr.SerializePubKey` for points. In memory, [bip32.ECPrivKey](../../../bip32/extendedkey.go)
already returns the key type that `schnorr.Sign` takes. No serialization
is required between the two calls.

The [HD draft](hd.md) hashes the raw private scalar for a hardened child
and the v6 packed point for a normal child. Changing either input would
change the subtree. This branch leaves both inputs, the root package's SEC
and packed APIs, and ECDH unchanged.

## Which bytes does the signer hash?

The [default signer](../../../internal/curve/waystone.go) uses tagged
SHA256. For a purpose such as `nonce`, let $T$ be SHA256 of the ASCII
string `secp521r1-schnorr/nonce`. The tagged hash is SHA256 of
$T$ twice followed by the input. Each purpose below has its own tag.

To expand an input to 66 bytes, hash the four-byte input length, the
input itself and a four-byte counter. Both integers are big-endian.
Concatenate blocks 0 and 1 and the first two bytes of block 2.

```text
mask = expand("aux", aux32 || encpoint(P))
t    = bytes(66, d) XOR mask
k    = int(expand("nonce", t || encpoint(P) || m)) mod 2^521
```

All 66 mask bytes participate in the XOR. Only the final nonce draw
loses its top seven bits. Fail if $k=0$ or $k\ge n$. In particular,
$n+1$ fails here, whereas the [v6 conversion](packed.md) yields 1.
The signer checks that the nonce input length fits in four bytes.
For ordinary signing this means $132 + |m| < 2^{32}$.

`schnorr.WithCSHAKE128()` replaces both expansions with cSHAKE128
using an empty function name and the full tag as customization string.
Either way, set $R=kG$ and use the same [verification equation](../../../internal/curve/schnorr.go).

```text
e = int(tagged("challenge", encpoint(R) || encpoint(P) || m))
s = (k + e*d) mod n
```

The challenge has no length field or counter. Reconstruct the point
header with `h & 0x0b` after validating the signature header. Hashing
the first 66 bytes of the signature directly would include the scalar
marker every time. The [batch verifier](../implementation/batch.md)
uses this same challenge for each item.

## Signing together

MuSig2 and adaptor signatures here are local extensions. The draft
specifies the ordinary signatures that come out of them.

* [MuSig2](../../../internal/curve/musig.go) keeps the v6 SHAKE256
  labels for aggregation, nonce generation and binding. It serializes
  all points with the new headers, including the points in the sorted
  roster. This changes aggregation weights, so parties must agree on
  the profile before exchanging nonce pairs. Shares and additive tweaks
  remain raw 66-byte scalars.
* [PreSign](../../../internal/curve/adaptor.go) uses the ordinary mask
  and expands `t || encpoint(P) || encpoint(T) || m` with the separate
  `adaptor/nonce` tag. The pre-signature consists of the typed nonce
  point and a raw response. Completing it gives a 131-byte signature.

Each MuSig2 signer sends two finite points. If the first column sums
to infinity, the second can still give a finite final nonce. Today
we abort because computing the binding coefficient requires both
column encodings. [BIP 327](https://bips.dev/327/#nonce-aggregation)
defines an extended encoding for these sums. Whether to adopt it and
how to handle a final sum at infinity remain open.

## What do the checks establish?

[Waystone.lean](../../../lean/Waystone.lean) implements both expansion
choices and checks that splitting and joining the header are inverses.
Its `prefixes` theorem characterizes all 128 preimages of each accepted
scalar in a 66-byte draw. With a uniform draw the accepted result is
uniform over nonzero scalars. The theorem says nothing about whether
a particular hash supplies uniform draws.

[WaystoneProofs.lean](../../../lean/WaystoneProofs.lean) proves that
valid private keys and finite curve points round-trip and that every
successful parse re-encodes to the same bytes. The
[signature codec](../../../lean/WaystoneSignature.lean) proves both
directions for 131-byte signatures. [The verifier](../../../lean/WaystoneVerify.lean)
checks the resulting points and scalar against the group equation.
The [generator](../../../lean/WaystoneVectors.lean) exercises the
[Go implementation](../../../protocols_test.go) with concrete examples.
The [fixtures](../../../testdata/waystone) include the public nonce
pairs and both shares for a tweaked, pre-roster session.

Run the checks from the repository root. The last command takes a
separately supplied CSV. It compares both signing modes byte for byte
and checks positive and negative verification rows.

```sh
go test ./...
./lean/check.sh
(cd lean && lake build Proofs)
(cd lean-vcv && lake build Security)
go run ./schnorr/testdata/check.go /path/to/test-vectors.csv
```

### Which proofs need to change?

The [typed short-challenge theorem](../../../lean-vcv/ShortChallenge.lean)
uses a 256-bit challenge space. Its repeat term is $2^{-256}$ and
the commitment prediction term is $1/n$. The
[additive-tweak game](../verification/tweaked-schnorr.md) lets the
caller choose a tweak for each request under a single base key.
It assumes fresh random nonces. The group equations for
[responses, shares and tweaks](../../../lean/PackedProofs.lean) still
apply to a given challenge. Three steps remain before claiming the same
coverage for the new signing implementation.

1. The [verifier proof](../verification/tweaked-schnorr.md#how-does-the-byte-verifier-fit-into-the-game)
   covers arbitrary input bytes and the final check of the typed game.
   Extend the game to raw byte queries and signing replies. Model
   the three counter blocks, public-key-bound mask and nonce failures.
   The cSHAKE alternative needs its own oracle assumptions.
   The v6 [byte game](../../../lean-vcv/CompactWire.lean)
   uses a different transcript.
2. Regenerate the [Goose translation](../../../lean-goose/README.md)
   and prove the changed parsers, hash calls, rejection branches and
   dependent signing paths. Model the deterministic batch coefficients
   separately from independent, nonzero reader draws.
3. Carry the new transcripts through the MuSig2 and adaptor games.
   The [malicious cosigner proof](../verification/musig2-security.md#what-would-finish-the-argument)
   already has open obligations for v6. Matching the final signature
   format doesn't close them.
