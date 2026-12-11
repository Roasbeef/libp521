# Complete addition on P-521

[point.go](../../../point.go) stores (X,Y,Z) with affine coordinates
(X/Z,Y/Z). The identity has representative (0,1,0). Scaling all three
coordinates by the same nonzero factor preserves the point. Testing Z
suffices to detect infinity among valid representatives.

For two inputs write xx = X₁X₂ and xy = X₁Y₂ + X₂Y₁, and likewise
for the other pairs. We use the a = -3 formulas from
[Renes, Costello and Batina](https://eprint.iacr.org/2015/1060),
Appendix A.2. As an example, xy costs one extra product once xx and yy
are available. Multiply the two sums X+Y, then subtract xx and yy.

    u = 3(xz - b·zz)
    v = 3(b·xz - 3zz - xx)
    w = 3(xx - zz)
    X = xy(yy + u) - yz·v
    Y = (yy + u)(yy - u) + w·v
    Z = yz(yy - u) + xy·w

The loop for kP starts at infinity. For each bit from 520 down to zero,
it computes both 2R and 2R+P and selects the next accumulator word by
word. After consuming a prefix j, the accumulator should represent jP.
A fixed iteration count alone doesn't establish constant-time execution.

[Scalar arithmetic](../../../scalar.go) follows the same prefix rule
modulo n. Each step adds reduced operands, subtracts n once and uses the
borrow to select the canonical result. The [field](field.md) uses a
different reduction because its modulus is 2⁵²¹ - 1.

[Benchmarks](benchmarks.md) · [Verification](../verification/overview.md)
