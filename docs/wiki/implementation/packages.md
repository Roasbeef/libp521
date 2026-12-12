# Following a key through the packages

The root [p521 package](../../../keys.go) accepts a 66-byte secret
in the interval [1,n). A compressed public key uses 67 bytes. The extra
byte tells us which of the two possible y coordinates to recover.
[internal/curve](../../../internal/curve) owns the fixed-limb arithmetic,
point encodings and transcript calculations shared by the three protocols.
The exported packages handle key ownership, wire formats and call order.

## From seed to signature

1. [bip32.NewMaster](../../../bip32/extendedkey.go) takes a 32 to 64 byte
   seed. The same file specifies the 98-byte reduction input, 64-byte
   chain code and tags for all three HD operations. Derive hardened children before calling Neuter. For a normal
   index, either path produces the same compressed point and chain code.
2. Use ECPrivKey for signing and ECPubKey for verification. Keep the
   parity byte through derivation and MuSig2 key aggregation.
3. [schnorr.Sign](../../../schnorr/signature.go) accepts arbitrary message
   bytes. CustomNonce supplies 32 auxiliary bytes. The default is all
   zeros. SerializePubKey drops the parity byte, and ParsePubKey recovers
   the even lift. A signature contains two 66-byte integers.

For several signatures, [BatchVerify](batch.md) takes the same typed
keys and signatures and a caller-supplied source of randomness.

For a payment point, [schnorr.PreSign](../../../schnorr/presignature.go)
takes the adaptor point as a compressed `p521.PublicKey` and returns a
133-byte `PreSignature`. Check a received one with its Verify method
before relying on it. Adapt takes the adaptor secret as a
`p521.PrivateKey` and returns an ordinary `Signature`. AdaptVerified
also takes the message, public key and adaptor point, and returns the
signature only if the secret matches the point and Verify accepts it. Extract takes
that signature and the adaptor point and returns the secret. The
[adaptor draft](../specs/adaptor.md) gives the equations.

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
transaction, pass its digest to `session.Sign(msg)`. A peer can use
either mode. Discard abandoned sessions, including any that might
have been consumed before a restart.

Supply fresh randomness on every attempt. Repeating the stream can
recreate a nonce pair even across separate processes.

Exchange PublicNonce values. Call RegisterPubNonce in roster order,
skipping the local signer. Sign the same msg once. Even a failed call
consumes the attempt. Exchange the 66-byte responses using Encode and
Decode, then call CombineSig in the same peer order. It checks all
shares when the last arrives. FinalSig stays nil until verification
succeeds. Serialize access to each session.

The [three-party test](../../../protocols_test.go) walks through both
rounds. The [MuSig2 draft](../specs/musig2.md) gives the equations for
the [session implementation](../../../schnorr/musig2/session.go).

[Overview](../overview.md) · [Proof coverage](../verification/overview.md)
