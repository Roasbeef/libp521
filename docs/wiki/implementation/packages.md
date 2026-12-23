# Following a key through the packages

The root [p521 package](../../../keys.go) accepts a 66-byte secret
in the interval [1,n). Use ParsePacked and SerializePacked for 66-byte
[HD and ECDH points](../specs/packed.md). ParsePubKey and SerializeCompressed
in the root package retain the 67-byte SEC encoding.
[internal/curve](../../../internal/curve) owns the fixed-limb arithmetic,
point encodings and transcript calculations shared by the three protocols.
The exported packages handle key ownership, wire formats and call order.

## From seed to signature

1. [bip32.NewMaster](../../../bip32/extendedkey.go) takes a 32 to 64 byte
   seed. The same file specifies the 66-byte reduction input, 64-byte
   chain code and tags for all three HD operations. Derive hardened children before calling Neuter. For a normal
   index, either path produces the same compressed point and chain code.
2. Use ECPrivKey for signing and ECPubKey for verification. Keep the
   parity bit through derivation and MuSig2 key aggregation.
3. [schnorr.Sign](../../../schnorr/signature.go) accepts messages shorter
   than $2^{32}-132$ bytes. CustomNonce supplies 32 auxiliary bytes. The default is all
   zeros. Use the Schnorr package's ParsePrivateKey and SerializePrivateKey
   for typed private keys. SerializePubKey and ParsePubKey preserve the
   full point. Serialize returns a [131-byte signature](../specs/waystone.md).
   ParseSignature recovers the 66-byte packed nonce and 66-byte scalar.
   It rejects the older expanded encoding.

For several signatures, [BatchVerify](batch.md) takes the same typed
keys and signatures. Pass nil to derive coefficients from the batch,
or pass a caller-supplied source of randomness.

For a payment point, [schnorr.PreSign](../../../schnorr/presignature.go)
takes the adaptor point as a `p521.PublicKey` and returns a
132-byte `PreSignature`. Check a received one with its Verify method
before relying on it. Adapt takes the adaptor secret as a
`p521.PrivateKey` and returns an ordinary `Signature`. AdaptVerified
also takes the message, public key and adaptor point, and returns the
signature only if the secret matches the point and Verify accepts it. Extract takes
that signature and the adaptor point and returns the secret. The
[adaptor draft](../specs/packed.md#adaptor-signatures) gives the equations.

## A shared secret

[PrivateKey.ECDH](../../../ecdh.go) multiplies a peer's public key by the
private scalar and returns the shared point in the 66-byte packed form.
The x coordinate is what standard ECDH returns, and clearing the high bit
gives it. The parity bit stays because $P$ and $-P$ share an x coordinate:
with x alone, negating a public key would leave the secret unchanged. Run
the result through a key derivation function together with the public keys.
It has the same unverified timing behavior as the rest of the library.

## Signing together

The API follows the btcec context and session sequence. The P-521 drafts
use different encodings and transcripts. Each participant creates a
[context](../../../schnorr/musig2/context.go) with WithKnownSigners.
If sorting is enabled, SigningKeys returns the sorted roster.

```go
session, err := ctx.NewSession(
    musig2.WithMessage(msg),
    musig2.WithNonceReader(random),
)
if err != nil {
    return err
}
```

Here `msg` is a 32-byte array and `random` is a cryptographic `io.Reader`.
If the Lightning commitment digest will only be known later, create
the session without `WithMessage` and exchange the nonce pair now.

```go
session, err := ctx.NewSession(musig2.WithNonceReader(random))
if err != nil {
    return err
}
pubNonce := session.PublicNonce()
```

Keep that session for one signing operation. Once you have checked the
transaction, pass its digest to `session.Sign(msg)`.

### Before the other keys are known

You can also reserve a nonce pair with just your own key and fresh
randomness. Send the 132 bytes returned by `pair.PublicNonce()`.
Keep the handle private.

```go
pair, err := musig2.GenNonces(key, random)
if err != nil {
    return err
}
pubNonce := pair.PublicNonce()
```

Once you know the roster, pass any agreed plain additive tweaks to
`NewContext` in order. Here `tweaks` is a `[][66]byte`. Each step must
leave a finite key. Check `ctx.CombinedKey()` against the key you
intend to sign for before attaching the pair.

```go
ctx, err := musig2.NewContext(key, false,
    musig2.WithKnownSigners(keys),
    musig2.WithTweaks(tweaks...),
)
if err != nil {
    return err
}
```

After checking the key, attach the pair in place of a reader.

```go
session, err := ctx.NewSession(musig2.WithPreGeneratedNonce(pair))
if err != nil {
    return err
}
```

A claim with the wrong signing key consumes the reservation. Copies of
the handle share that state. The [two-party test](../../../testdata/waystone/tweaked.txt)
combines an early reservation with a peer who knows the message.

### Finishing the round

Discard abandoned sessions and reservations, including any that might
have been consumed before a restart.

Supply fresh randomness on every attempt. Repeating the stream can
recreate a nonce pair even across separate processes.

Exchange 132-byte PublicNonce values. Call RegisterPubNonce in roster order,
skipping the local signer. Sign the same msg once. Even a failed call
consumes the attempt. Exchange the 66-byte responses using Encode and
Decode, then call CombineSig in the same peer order. It checks all
shares when the last arrives. FinalSig stays nil until verification
succeeds. Serialize access to each session.

The [three-party test](../../../protocols_test.go) walks through both
rounds. The [MuSig2 draft](../specs/packed.md#musig2) gives the equations for
the [session implementation](../../../schnorr/musig2/session.go).

[Overview](../overview.md) · [Proof coverage](../verification/overview.md)
