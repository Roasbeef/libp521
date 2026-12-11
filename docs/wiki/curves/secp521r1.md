---
title: secp521r1
type: curve
updated: 2026-12-11
sources: [SEC 2 section 2.6.1]
---

# secp521r1

The [Bitcoin upgrade proposal](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338)
names NIST P-521, a.k.a. secp521r1. [SEC 2, §2.6.1](https://www.secg.org/sec2-v2.pdf)
gives the generator, the curve coefficient b and the order n. The cofactor
is one. The curve equation is

    y² = x³ - 3x + b (mod p),  p = 2⁵²¹ - 1.

We need two kinds of multiplication to verify a Schnorr signature. When we
double a point, the tangent has numerator 3x² - 3. We compute that product
in the coordinate field modulo p. When we negate a challenge e to compute
sG + (-e)P, we take the negative modulo n.

Both moduli fit in nine 64-bit words. Only p lets us replace 2⁵²¹ by 1.
As an example, the integer n is a valid field element and an invalid secret
key. We'll keep the two types separate all the way through
[the protocols](../concepts/protocols.md).

[Overview](../overview.md)
