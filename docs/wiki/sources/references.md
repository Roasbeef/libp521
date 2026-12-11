---
title: References
type: sources
updated: 2026-12-11
---

# References

The [December 2026 design](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338)
motivates the curve choice. [SEC 2](https://www.secg.org/sec2-v2.pdf),
section 2.6.1, defines the parameters. P-521 remains vulnerable to
Shor's algorithm.

The [protocol notes](../concepts/protocols.md) link each BIP where we
use it. For the proof structure, compare the
[Finney arithmetic project](https://github.com/Roasbeef/finneycurves/tree/41a059d/lean-goose)
with [btclean's replay procedure](https://github.com/Roasbeef/btclean/tree/master/Verification/Btcd).
Finney separates the arithmetic model from the proof about Go. In btclean,
the replay also checks that the translation still matches its source.

[Overview](../overview.md)

For the group-order certificate we used the P-521 factorization on
[page 6 of the SECRYPT paper](https://sites.iiserpune.ac.in/~ayan/published/SECRYPT_2017_13.pdf#page=6),
[FactorDB](https://factordb.com/index.php?id=1100000007601213585)
and PARI/GP to find witnesses. The certificate checks each prime and
factorization in Lean. Replay requires no network lookup of these numbers.
