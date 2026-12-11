---
title: Reducing a field product
type: implementation
updated: 2026-12-11
sources: [docs/wiki/curves/secp521r1.md]
---

# Reducing a field product

Write B = 2⁵²¹. A [field element](../curves/secp521r1.md) lies in
[0, B - 1). On a 64-bit machine we can store the low 512 bits in eight
words. That leaves nine bits in the last word. We'll number the words
from the least significant end.

Multiply two such elements. The product x fits in 1042 bits, so we can
split it into two 521-bit pieces.

    lo = x % B
    hi = x / B
    x  = lo + hi + hi * (B - 1)

The last term vanishes modulo p. In the word array the split runs through
word 8. Its low nine bits finish lo. The remaining 55 bits start hi, so
the low nine bits of word 9 complete the first word of hi.

How many times do we need to subtract p? Since x < p² < pB, hi < p.
The low half can equal p. Thus lo + hi < 2p, and one subtraction suffices.

There's a convenient way to detect that subtraction. Add 1 to the sum
and inspect bit 521. If set, the low 521 bits already hold the sum minus
p. Otherwise undo the increment. As an example, when lo = p and hi = 0,
the increment sets bit 521 and leaves zero below it.

[Proof obligations](../verification/overview.md) · [Overview](../overview.md)

## Following one addition through Goose

The [generated add method](../../../internal/curve/product_generated.go)
uses this same increment trick. Its first carry is one. Take x = p − 1
and y = 1. Adding the carry gives p + 1 = 2⁵²¹. The low eight words
are zero and word eight is 512. The correction is zero, and masking the
top word leaves the canonical zero. If y is zero instead, word eight
is 511 and the correction subtracts one, restoring p − 1.

The [word model](../../../lean-goose/LimbAdd.lean) records the low
words and the final carry or borrow separately. For m words of base W,
the two identities are

    value(sum) + W^m · carryOut = x + y + carryIn
    value(diff) + y + borrowIn = x + W^m · borrowOut

The [Go proof](../../../lean-goose/FieldAdd.lean) reads both operands,
follows the nine calls to Add64, applies the correction bound, then
follows the nine calls to Sub64. It establishes that the returned
nine-word integer equals (x + y) mod p for x < p and y ≤ p. Allowing
y = p covers the complement used when subtracting zero. The [generated
reducer proof](../../../lean-goose/Reduce.lean) follows the overlapping
reads at bit 521 for every 18-word input below p². It proves the
remainder is canonical and the input array is unchanged.

## From the product to the code

The [generator](../../../internal/curve/gen.go) expands the fixed loop
bounds in [the reference code](../../../internal/curve/product_test.go).
The [generated multiplier](../../../internal/curve/product_generated.go)
adds one row at a time. At column j of row i,
[mac](../../../internal/curve/field.go) adds x[i] · y[j], the old word
at i+j, and the carry.
Set W = 2⁶⁴. The largest sum is (W - 1)² + 2(W - 1) = W² - 1, so the
high word fits in the next carry. No previous row reached i+9. We can
store the last carry there directly.

For a square, x[i] · x[j] occurs twice whenever i and j differ. We compute
the 36 terms above the diagonal, double the sum, then add nine squares.
That saves 36 word multiplications. The extra carry chains also cost time,
so we [measure both paths](benchmarks.md).

The last doubling step writes a carry. The first diagonal addition
reads it. Why can we reuse the register without clearing it? Let $C$
be the sum above the diagonal and $D$ the sum on the diagonal. Then

$$
2C \le 2C+D=x^2 < p^2 < (2^{64})^{18}.
$$

So doubling leaves a zero carry. The
[Lean proof](../../../lean-goose/Square.lean) keeps this carry in
the input to the second addition until it establishes the bound.

## Inversion

If z = x^(2ᵏ - 1), squaring z k times and multiplying by the old z gives
x^(2²ᵏ - 1). Each iteration doubles the length of the run of ones in the
exponent. We save the powers for runs of two and four along the way.

After 512 ones, append four, two and one. Two more squarings and one
multiplication by x append 01. The resulting exponent is
4(2⁵¹⁹ - 1) + 1 = p - 2. For nonzero x, Fermat's little theorem gives
x · x^(p-2) = 1 mod p. The Go function maps zero to zero. A caller that
requires an inverse has to exclude zero.


## Reproducing the field code

Run `go generate ./internal/curve` from the root. For a read-only check,
run `(cd internal/curve && go run gen.go -check)`. The Goose replay runs
this check before translating the generated Go. The generator emits the
same carry and borrow chains for add and reduce. In reduce, the adder
takes the high word directly from the two adjacent product words.

TestProducts checks the expanded schedules against the loops for
boundary values and reproducible random inputs. These comparisons
provide regression coverage. The [multiplication](../../../lean-goose/FieldMul.lean)
and [squaring](../../../lean-goose/FieldSquare.lean) proofs follow the
translated reads and writes for all canonical inputs.
