---
title: Adapting the Bitcoin protocols
type: concept
updated: 2026-12-11
sources: [BIP 32, BIP 340, BIP 327]
---

# Where the extra bits go

[BIP 32](https://bips.dev/32/) splits 64 bytes of HMAC output in half.
The left half supplies a candidate scalar. On P-521 even the entire
512-bit output leaves out most of the scalar range. Padding the left half
with zeroes preserves every bit of that limitation.

One candidate is a domain-separated extendable-output function (XOF).
For example, take 66 bytes, clear the top seven bits and reject values
at or above n. Every 521-bit candidate then has the same number of
preimages under the mask. A secret key or signing nonce must also exclude
zero. A challenge can be zero. Expansion doesn't increase seed entropy.

Before we specify a transcript we need to decide how to frame variable
length inputs, separate each use, handle rejection and bound timing on
secret inputs. A keyed derivation needs its own construction and test
vectors. These are design questions. None of the BIPs below specifies a
P-521 wire format.

## Schnorr

For a [BIP 340](https://bips.dev/340/)-style signature, the first half
encodes a field element r and the second a scalar s. At full byte widths
that's 132 bytes. Verification reconstructs R = sG - eP and checks that
R is finite, has even y and has x coordinate r. Signing and verification
have to derive the same e from r, the x-only public key and the message.
A vector with r = p and another with s = n check the two bounds separately.

## HD wallets

For a non-hardened index i, both sides must derive the same tweak t and
child chain code from the parent public data. Test (d + t)G = dG + tG
and compare the chain codes too. An x-only key loses a sign here. The
derivation needs a parity convention before we can encode an extended
public key. Hardened derivation includes parent secret material. The
master key, chain code length and extended key versions also need specs.

## MuSig2

[BIP 327](https://bips.dev/327/) combines two public nonces per signer
using a coefficient derived from the session. We need separate domains
for key aggregation, nonce generation and nonce combination. The final
challenge has to match the single-signer scheme exactly. Test that a
two-party aggregate signature passes the ordinary verifier, including
cases where the aggregate key or nonce needs negation. A signer must
consume each secret nonce pair once, even if signing aborts.

[Overview](../overview.md)
