# Complete addition on P-521

[point.go](../../../internal/curve/point.go) stores (X,Y,Z) with affine coordinates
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

## Reusing a field element

A field element occupies 72 bytes. In the point formulas we can give
each operation a destination and reuse a temporary once its last
reader has finished. For example, [addition](../../../internal/curve/point.go)
computes the mixed term $X_1Y_2+X_2Y_1$ as follows.

```go
a.addTo(&p.x, &p.y)
b.addTo(&q.x, &q.y)
xy.mulTo(&a, &b)
a.addTo(&xx, &yy)
xy.subTo(&xy, &a)
```

Why can the last line overwrite `xy`? The [generated subtraction](../../../internal/curve/product_generated.go)
reads every input word before its single array assignment. The
[proof](../../../lean-goose/FieldSub.lean) returns both read permissions
to the caller to recover exclusive access to the destination. When
doubling calls `xy.addTo(&xy, &xy)`, the [caller](../../../lean-goose/Element.lean)
splits ownership of one array into two read permissions and joins
them again before writing. Multiplication and squaring use distinct
input and output arrays here.

The [shared final step](../../../lean-goose/PointAdd.lean) uses the
same expressions for $X$ and $Y$ in both operations. Doubling sets
$Z=4(2YZ)Y^2=8Y^3Z$ using the input coordinates. The caller selects
the formula by operation. The scalar digit never selects a formula.

The variable-base scan still reads all 15 nonzero multiples in
each of its 130 four-bit windows. The [regression test](../../../internal/curve/projective_test.go)
checks the exact projective coordinates against the original formulas
before any affine conversion.

## From Go coordinates to a group operation

Each field operation returns a nine-word value below p. The
[operand proofs](../../../lean-goose/Element.lean) carry that bound
forward with the value, so we can apply the next field theorem
without an assumption about the intermediate result.

[PointAdd.lean](../../../lean-goose/PointAdd.lean) checks the translated
`point.add` and `point.double` methods against the same
[integer formulas](../../../lean/PointModel.lean) that
[PointBridge.lean](../../../lean/PointBridge.lean) interprets over the
field. For instance, before casting $x+p-y$ into the field we prove
$y<p$. This rules out truncation in natural-number subtraction.

The Go proofs take canonical coordinates. The group proofs also require
that the inputs represent curve points. They apply to equal inputs,
opposites and the identity. Neither proof validates a wire encoding.

## Comparing projective points

Two triples can represent the same point with different values of $Z$.
The [Go comparison](../../../lean-goose/PointEqual.lean) first checks
$X_1 Z_2 = X_2 Z_1$ in the field. Only if that holds does it check
$Y_1 Z_2 = Y_2 Z_1$. Each product has a unique nine-word encoding.
The proof still assumes the Go rule for equality of these arrays.

The [group theorem](../../../lean/PointBridge.lean) requires both
triples to represent points. This matters at infinity. The valid
triple $(0,1,0)$ compares equal to every nonzero scaling of itself.
The invalid triple $(0,0,0)$ would pass both checks against every
point, so callers must establish that representation invariant first.

## Four bits at a time

Set both inputs to P. The mixed terms become 2XY, 2YZ and 2XZ.
Substitute Y²Z = X³ − 3XZ² + bZ³ in the last coordinate and the sum
reduces to 8Y³Z. This specialization saves a product and replaces three
products with squares. It also works for the identity.

For kP, build slots 1 through 15 by doubling slot i for slot 2i, then
adding P for slot 2i+1. Start with P if bit 520 is set, or the identity
otherwise. That leaves exactly 130 four-bit digits. Given a prefix j,
four doublings followed by the selected addition turn jP into (16j+d)P.

The [Go loop proof](../../../lean-goose/PointMul.lean) counts down the
remaining windows $j$. At the start of each pass, the accumulator
represents $\lfloor k/16^j \rfloor P$. The next index is $4j-4$.
For $j=1$ the loop consumes the low nibble, then the index becomes
$-4$ and the loop exits. The [group proof](../../../lean/PointBridge.lean)
shows why this works for every 521-bit input, including $k=0$.

The lookup starts at the identity and scans slots 1 through 15. For a
digit d and slot i, the word (d XOR i) − 1 has its high bit set only
when d = i. A zero digit selects no slot, so the identity survives.
The memory addresses in this scan depend on the loop counters. We
haven't established constant-time execution of the compiled program.

The four-bit scan computes a point $kP$. To multiply two scalars
modulo $n$, [scalar arithmetic](../../../internal/curve/scalar.go) uses
two [Montgomery products](benchmarks.md#scalar-arithmetic-modulo-the-group-order).
The [coordinate field](field.md) instead folds each product at bit
521 because its modulus is 2⁵²¹ − 1.

[Benchmarks](benchmarks.md) · [Verification](../verification/overview.md)

## Four doublings per window

Every four-bit window of the Schnorr challenge starts by computing $16P$.
Four calls to `double` would each compute a new tangent from the point
returned by the previous call. Following [the P-521 tangent formulas](https://github.com/anthropics/crypto-notes/tree/main/notes/000002-fast-p521-p384),
[`fourDoubles`](../../../internal/curve/tangent.go) carries the tangent
through the first three rounds. The last round only needs the point.

At an affine point $(x,y)$ with a nonzero scale $Z$ we keep

$$
X=Z^2 x,\qquad N=2Z^3 y,\qquad L=Z^4(3x^2-3).
$$

For example, the next scale is $ZN$. The
[step proof](../../../lean/Tangent.lean) shows that this scale stays
nonzero and that the updated values represent the doubled point. At the
end we return to ordinary homogeneous coordinates $(2ZX,N,2Z^3)$.

The first window starts at infinity. The formulas alone would produce
$(0,0,0)$, which would pass a cross-product comparison against *any*
point. We OR the low bit of the output ordinate with a mask computed
from all nine words of the input $Z$. [The bit proof](../../../lean/TangentWords.lean)
shows that the mask is one exactly when $Z=0$. This restores $(0,1,0)$.

[`mulChallenge_agrees`](../../../lean/PointBridge.lean) compares the two
scans as group points for every $e < 2^{256}$. Their coordinate triples
can differ. [Goose](../../../lean-goose/PointMul.lean) checks that each
iteration computes the new triple. The [test vectors](../../../testdata/tangent.txt)
also pin its exact coordinates for scaled inputs, infinity and digits
spanning limb boundaries. The full-width scalar loop still uses four
ordinary doublings.

## Why does the formula cover every input?

[Complete.lean](../../../lean/Complete.lean) handles infinity, opposites,
doubling and distinct x coordinates. In the last case we must show the
result has nonzero scale. The formula factors that scale into a power of
the x difference and the y coordinate of the difference point. A finite
point with y = 0 would have order two, impossible in a subgroup of odd
prime order n.

[Cofactor.lean](../../../lean/Cofactor.lean) closes the subgroup condition.
The generator has order n, so n divides the group size. There are at
most two points per x and one infinity, leaving only n and 2n as possible
sizes. To rule out 2n, Lean checks that X^(2^521) − X² has a multiplicative
inverse modulo X³ − 3X + b. A root of the cubic would make that invertible
element vanish by Fermat's theorem. Thus there is no point of order two,
and Cauchy's theorem rules out an even group size.

[Coordinates.lean](../../../lean/Coordinates.lean) also checks the parity
choice in lift. The two possible y values sum to the odd modulus, hence
exactly one has the requested parity.

## Fixed-base multiplication

When the point is G we can compute all the shifted multiples once.
[base.go](../../../internal/curve/base.go) builds 105 rows on package
initialization. Row i holds the first sixteen positive multiples of
32ⁱG. Double its last point to get the first point in the next row.
Every invocation reads the same table, including key generation,
the nonce points and the public tweak in child derivation.

The [builder proof](../../../lean-goose/BuildRows.lean) checks all
105 rows on return. The [lookup proof](../../../lean-goose/Lookup.lean)
takes a read-only share of a row. The [initializer](../../../lean-goose/Initialize.lean)
stores the table pointer and makes both the pointer and all its rows
available for repeated reads. [MulBase.lean](../../../lean-goose/MulBase.lean)
uses that share to select and add one signed point per row.

Starting at the low end of the scalar, take five bits d and a carry c
from the preceding row. Set s = ⌊d/16⌋. The signed digit is d+c−32s,
and the next carry is s. For example, d = 31 and c = 1 contribute
zero here and one in the next row. The digit always fits in [−16,16].
Only bit 520 remains for the last row, so it cannot produce a carry.

The scan visits every positive multiple in the row. A zero magnitude
leaves the identity in the accumulator for that lookup. For a negative
digit we negate the selected Y coordinate. The main loop needs one
complete addition per row and no doublings. The [tests](../../../internal/curve/base_test.go)
check all table entries, both signs and every possible digit and carry
at every window position.

## Which table entries do we read?

Compare two scalars that differ in a single digit. They select different
points, but each lookup visits the same slots in the same order.
[WindowTrace.lean](../../../lean/WindowTrace.lean) records the scalar
word indices, the branch for a digit that spans two words, the table
slots and the point operations after the tables have been built.

| Loop | Windows | Slots read in each row |
|---|---:|---|
| Generator | 105 | 0 through 15 |
| Full scalar | 130 after the high bit | 1 through 15 |
| Public challenge | 64 | 1 through 15 |

For each loop, Lean proves that discarding the trace gives the original
point computation. It also proves that any two inputs to the same loop
produce identical traces. For example, the generator reads a second
word when a digit starts past bit 59. The window index alone determines
that branch.

The model treats a point load, a masked selection and each point operation
as indivisible. It covers the loop schedule. Timing inside those operations
and the instructions emitted by the Go compiler remain open.
