---
title: From a residue to Go
type: verification
updated: 2026-12-14
sources: [docs/wiki/sources/references.md]
---

# From a residue to Go

> **Packed points, draft 6.** Start with the [current protocol](../specs/packed.md#what-can-we-replay), [Go contracts](coverage.md) and [games](vcvio.md#packed-points). The historical explanations below refer to [draft 1 and its source](https://github.com/Roasbeef/libp521/blob/514e95eb571c7954e773dbfc6953d51299dde70a/docs/wiki/verification/overview.md).

The [field reduction](../implementation/field.md) gives us a first
contract. Given two arrays representing a and b in [0, p), multiplication
must return an array representing (a · b) % p. Canonical output matters.
An array containing p would satisfy a congruence test for zero and fail
a word-by-word comparison with zero.

There are three separate checks to run.

1. Prove the reduction identity and its bounds over natural numbers in Lean.
2. Interpret the little-endian words as a sum of powers of 2⁶⁴ times
   their coefficients. Prove that each multiply and carry preserves
   the running sum, then show that the shifts implement the split at bit 521.
3. Translate the Go bodies with Goose. Use Perennial to relate the arrays,
   loops and calls to the word model. Regenerate the translation during
   replay so a Go edit can't leave a passing proof about stale code.

The [reference projects](../sources/references.md) show how to pin the
translator alongside the program logic. A functional proof about translated
Go still leaves the compiler and timing behavior outside the theorem.

[Overview](../overview.md)

## What we can replay

[Field.lean](../../../lean/Field.lean) proves the correction bound and
the result of adding or subtracting represented integers. The `mac_eq`
and `row_eq` lemmas account for both halves of a word product and the
carry into the next column. Induction over the rows gives `field_product`.
The square proof separates the diagonal from the cross terms. The
`high_word` and `high_top` lemmas check the arithmetic of the split.

[Arithmetic.lean](../../../lean/Arithmetic.lean) proves the carry and
borrow recurrences, scalar addition and a bit-scanning invariant.
[Proofs.lean](../../../lean/Proofs.lean) applies Lucas–Lehmer to p and
uses Fermat's little theorem to prove the inversion chain correct on
every nonzero field element.

## Which point are we multiplying?

Start with the generator in [Spec.lean](../../../lean/Spec.lean).
The mathlib proof checks that it is a nonsingular point on the
specified curve over ZMod p. To check nG = 0, we generate the binary
addition chain for (n - 1)G. The [generator](../../../lean/GenerateOrder.lean)
supplies a slope at each step so the [checker](../../../lean/Certificate.lean)
can verify a multiplication identity instead of computing an inverse.
Lean checks all 912 finite steps of the [chain](../../../lean/Order.lean).
The last point is -G. Adding G gives infinity.

[Lucas.lean](../../../lean/Lucas.lean) and [PrimeN.lean](../../../lean/PrimeN.lean)
prove n prime. Since G is finite, [Group.lean](../../../lean/Group.lean)
concludes its order is exactly n. The group proofs establish the bit
loop invariant, parity normalization, public derivation and response
equations for Schnorr and a pair of MuSig2 signers. They take the
challenge and adjusted scalars as inputs. The Go proofs below track their
computation in the formula model. The [Schnorr proof](../../../lean/Response.lean)
relates the encoded response to the verifier. The [HD proof](../../../lean/HDPoint.lean)
covers the two child calculations for a common tweak. Relating the
complete MuSig2 transcript to the group equation remains open.

[Projective](../../../lean/Projective.lean) establishes polynomial
identities for the complete addition formula. [Complete](../../../lean/Complete.lean)
proves that the formula represents mathlib addition for points killed by n.
[Cofactor](../../../lean/Cofactor.lean) proves that every P-521 point
meets that condition. It also proves scalar multiplication by induction
over a list of bits. [Coordinates](../../../lean/Coordinates.lean)
covers negation, infinity, equality by cross products, affine conversion
and square-root testing. It proves that lifting a valid point's x
coordinate with its original parity recovers y. For any roster length,
`aggregate_verified` sums the individual verification equations. Its
inputs already contain adjusted nonce points and weighted public keys.

[Window.lean](../../../lean/Window.lean) proves that specialized doubling
agrees with complete addition, including at infinity. It constructs the
multiples recursively and proves that the high bit and 130 base-16 digits
compute kP for every k below 2⁵²¹. A separate word lemma covers the
lookup mask. The Go proof below uses the same recurrence over canonical
coordinate triples so both Lean builds can import it.

[FixedBase.lean](../../../lean/FixedBase.lean) proves the signed
five-bit recurrence for every 521-bit scalar. Its invariant accounts
for the carry into the next row. A separate mask lemma includes the
sixteenth positive multiple. Neither statement establishes that the
Go initializer populated the table or that the compiled lookup reads
the intended addresses. Goose translates the initializer and helpers.
The [initializer proof](../../../lean-goose/Initialize.lean) tracks
the generator table separately from the imported packages.

The [executable examples](../specs/vectors.md) cover successful
transcripts under the SHAKE256 profile. They use a Jacobian oracle.
The [Jacobian proof](../../../lean/Jacobian.lean) checks the
oracle’s doubling and mixed addition with any finite affine point. The oracle represents
a finite point by $X=xZ^2$ and $Y=yZ^3$. Its formula for equal
$x$ coordinates branches on whether the ordinates agree. Equal
points double. Opposite points give $Z=0$.

The [loop proof](../../../lean/OracleLoop.lean) follows all 521 bits
in the executable `base` and `inverse` loops. After $i$ iterations
each loop has processed the highest $i$ bits. This identifies the
point as the corresponding multiple of $G$ and the inverse accumulator
as the corresponding power modulo $p$. For $k < 2^{521}$, normalization
returns the affine coordinates of $kG$ with $Z=1$ or the all-zero
result at infinity.

The draft's `times` loop first reduces the multiplier modulo $n$.
`times_correct` uses the group order to show that this leaves the
multiple unchanged for every point. `plus_correct` follows the running
Jacobian sum through the list, then checks its affine coordinates.
Both statements start with points on the curve. They include infinity,
an empty sum and cancellation.

The [draft decoder](../../../lean/DraftLift.lean) squares the
curve polynomial 519 times and selects a root with the requested
parity. `liftX_recovers` proves recovery for either sign of a finite
point given its canonical 66-byte x coordinate. `liftX_sound` works
backwards from a successful decode to the input width, canonical x,
curve equation and parity. This also rules out success for parity
values above one.

For a valid secret and nonzero nonce, `oracle_signature` splits
the vector generator’s signature into two 66-byte halves and proves
that they satisfy the acceptance predicate. The proof works for
any expansion profile. The Keccak permutation remains outside this proof.

[`pair_signature`](../../../lean/PairOracle.lean) checks the
`aggregate` and `combined` records emitted by `musigPair`. For either
nonce mode, the combined signature satisfies `Triple.accepts` under the
emitted key when the aggregate key and combined nonce scalars are
nonzero and the second secret is below $n$. Only the second secret
needs this bound for the algebra because the oracle reduces the first
weighted secret before applying the key sign. Both secrets must still
be valid signing keys in Go.

The proof combines the two scalar responses in $\mathbb{Z}/n$ and
uses the verified Jacobian loop for the aggregate points. The oracle
has no rejection branch.

[`pair_records`](../../../lean/PairRecords.lean) checks all six
records against the draft. It requires two distinct compressed keys
from valid secrets, 32-byte seeds, a nonzero first weight and a finite
aggregate. All four nonce scalars must be nonzero, the pairs distinct
and both column sums and the combined nonce finite. The proof runs
`roster`, both calls to `start` and `attempt`, then `combine` and
`verify`. It covers either choice of message binding. The oracle
applies the aggregate sign to a weighted secret. The draft applies
it to the weight before multiplying. The responses agree modulo $n$.
This comparison covers the two-party oracle and the executable draft.
It leaves the public Go call sequence as a separate obligation.

The [MuSig2 model](../../../lean/Drafts.lean) stores an optional
message with the nonce pair. The `wrong_message` theorem proves that
a conflicting digest consumes the state and returns no share.
`consumed` covers both nonce generation modes, including failure.
These statements concern the pure transition. The Go proofs track the shared
callback pointer under serialized access. Relating every reachable
public session state to this transition remains open.

[Batch.lean](../../../lean/Batch.lean) proves that valid equations pass
the weighted check and that at most one weight can cancel a given
nonzero residual with all other terms fixed. The proof starts with
points and scalars. [Buckets.lean](../../../lean/Buckets.lean) proves
the four-bit bucket recurrence and its application to all 131 windows
of the batch right-hand side in the abstract group. The
[Go equation proof](#how-the-verifier-prepares-a-batch-row) covers
each input before weighting. The [Go bucket loop](../../../lean-goose/MultiScalar.lean)
has a separate proof over projective coordinates. The [public batch proof](../../../lean-goose/PublicBatch.lean)
tracks the actual coefficient draws. The [row proof](../../../lean/RowExact.lean)
derives the curve point hypotheses. Establishing the distribution of
the draws remains open.

[`scanTerms_eq`](../../../lean-goose/Scan.lean) identifies the projective
loop with the [shared bucket model](../../../lean/BucketModel.lean).
[`scan_correct`](../../../lean/BucketBridge.lean) proves that the
result represents the sum of scalar multiples for input triples
representing curve points and scalars below $n$. The proof distinguishes
an empty bucket from an occupied bucket whose sum is infinity. Either
can leave the running sum at infinity. Skipping that addition preserves
the accumulator. After $i$ windows the accumulator represents the
abstract sum with the lowest $131-i$ digits removed from each scalar.

[`weighted_equation`](../../../lean/BatchEquation.lean) starts with
the same row order on both sides. Each nonce term comes first, followed
by the key term with the reduced product of the weight and challenge.
The proof relates the repeated scalar reductions to a single reduction
of the sum. The final cross products agree exactly when the sum of
weighted residuals is zero. The theorem assumes the term order, the
point representations and weights below $n$. The Go proof separately
checks the nonzero weights and rejects an empty batch.

## Which Go functions have proofs?

[Goose](../../../lean-goose/Code/github_com/roasbeef/libp521/internal/curve.lean)
translates 81 of 84 named functions and methods in `internal/curve`, including
`SigningGroup.Start` and the closure that consumes the signing nonce.
The [root keys](../../../lean-goose/Code/github_com/roasbeef/libp521.lean),
[bip32](../../../lean-goose/Code/github_com/roasbeef/libp521/bip32.lean)
and [schnorr](../../../lean-goose/Code/github_com/roasbeef/libp521/schnorr.lean)
snapshots contain all 8, 10 and 16 named functions and methods respectively.
The [MuSig2 snapshot](../../../lean-goose/Code/github_com/roasbeef/libp521/schnorr/musig2.lean)
contains all 18 functions and methods in the package, including
unexported helpers.

The [SHA-3 interface](../../../lean-goose/Code/crypto/sha3.lean)
gives Goose the function identifier for `crypto/sha3.SumSHAKE256`.
The replay regenerates this interface from the installed Go library.
The [proof import](../../../lean-goose/GeneratedProof/crypto/sha3.lean)
only exposes that interface. We do not use the streaming types, so we
supply no proof instances for them. `wp_shakeProfile` checks that the
constructor selects this function and the exact label `SHAKE256`.
It never invokes the function. Its callers still need `ExpansionSpec`
for the requested output size.

| Perennial proof | What it establishes under the Go semantics and package assumptions |
|---|---|
| [Correction](../../../lean-goose/Correction.lean) | `correction` matches the model for ten-bit inputs. `chooseWord` selects the requested word for a bit input. |
| [Mac](../../../lean-goose/Mac.lean) | `mac` returns both halves of the exact product plus the old word and carry. The file also checks the translated standard library Add64 and Sub64 expressions. |
| [Parameters](../../../lean-goose/Parameters.lean) | `prime`, `order`, `curveB`, `basePoint` and `infinity` return the specified arrays or points. The parameter limbs decode to the shared Lean constants. `SigningGroup.Key` returns the cached 66 bytes. |

The [generated field addition proof](../../../lean-goose/FieldAdd.lean)
shows that the translated method returns the canonical sum modulo p
for nine-word inputs x < p and y ≤ p. It uses the same carry and borrow
expressions as the translated standard library calls.
[Field subtraction](../../../lean-goose/FieldSub.lean) requires
x < p and y < p. The proof follows eight full-word complements and the
top-word XOR inside the carry chain. It applies the arithmetic addition
theorem with p − y as its second operand. When y = 0, that operand is exactly p.

[Reduce.lean](../../../lean-goose/Reduce.lean) proves that the generated
reducer preserves the 18 input words and returns their value modulo p
when that value is below p². The low 521 bits can equal p. The high
part is strictly smaller, so a single correction still suffices.

[FieldMul.lean](../../../lean-goose/FieldMul.lean) follows the 81
multiply-adds in the generated multiplier. Each row emits one word
and passes the other nine to the next row. The
[row invariant](../../../lean-goose/Product.lean) equates the resulting
18 words with the integer product before calling the reducer.

[FieldSquare.lean](../../../lean-goose/FieldSquare.lean) follows the
36 cross terms, their doubling and the nine diagonal terms. The
[carry proof](../../../lean-goose/Square.lean) shows why the first
diagonal addition can reuse the carry from the last doubling step.
Both methods require canonical nine-word operands. Their destination
proofs preserve the separate input arrays. Addition and subtraction
also allow the output to replace an input. See the [ownership
argument](../implementation/points.md#reusing-a-field-element).

[Squares.lean](../../../lean-goose/Squares.lean) covers nonnegative
counts below 2⁶³. After $j$ squares, the current field element
encodes $x^{2^j}$ modulo $p$, and the remaining count $m$ satisfies
$j+m=\mathrm{count}$. A loop iteration sends the next square to a
temporary and the following one back to the original slot. On exit
only $m=0$ or $m=1$ is possible. The latter needs one last square.

[Inverse.lean](../../../lean-goose/Inverse.lean)
proves the translated method returns $x^{p-2} \bmod p$ for every
canonical input, including zero. For nonzero inputs,
[inv_eq](../../../lean/Field.lean) and
[inverse_correct](../../../lean/Proofs.lean) identify this residue as
the multiplicative inverse.

The same file follows `point.affine` through one inversion and two
multiplications. Given canonical X, Y and Z, the returned words decode
to $XZ^{p-2} \bmod p$ and $YZ^{p-2} \bmod p$.
[affine_residues](../../../lean/Coordinates.lean) identifies this pair
with the coordinates of a represented point, including the sentinel
pair (0,0) at infinity. The mathlib and Goose checks run separately.

[PointAdd.lean](../../../lean-goose/PointAdd.lean) proves the Go
methods, including their shared `finish` call, return the three
canonical residues specified by
[PointModel.lean](../../../lean/PointModel.lean).
[PointBridge.lean](../../../lean/PointBridge.lean) proves that those
residues represent the group sum or double when the inputs represent
points on the curve. The two builds import the same model. See the
[coordinate derivation](../implementation/points.md#from-go-coordinates-to-a-group-operation).

[PointChoose.lean](../../../lean-goose/PointChoose.lean) follows one
loop over X, Y and Z. After j iterations each coordinate contains the
first j limbs of the selected input followed by zeros. For nine-limb
coordinates and a selector of zero or one, the result equals the entire
first or second input respectively. This also covers infinity.

[Lookup.lean](../../../lean-goose/Lookup.lean) follows the nested scan
in `lookup`. For a four-bit digit and a 16-entry table of points with
nine limbs per coordinate, zero returns the identity even if row zero
contains something else. Digits 1 through 15 return the corresponding
row. The caller retains the original table. The proof leaves the
construction of the multiples to `point.mul` and makes no timing claim.

[PointMul.lean](../../../lean-goose/PointMul.lean) proves the translated
`point.mul` constructs all 15 nonzero rows, reads the high bit and
processes each four-bit window. Given canonical coordinates and a
nine-limb scalar $0 \le k < 2^{521}$, the returned coordinates encode
`Triple.scanDigits a k 130`. For an input representing $P$,
[`Triple.mul_correct`](../../../lean/PointBridge.lean) proves those
coordinates represent $kP$. This covers zero and infinity. The separate
fixed-base path uses a different table and digit schedule.

[PointOps.lean](../../../lean-goose/PointOps.lean) composes the field addition and subtraction
proofs. Tripling calls the adder twice and returns 3x mod p for x < p.
Point negation leaves X and Z intact and computes (p − Y) mod p for
a canonical Y. The separate [coordinate proof](../../../lean/Coordinates.lean)
explains why that transformation negates a represented point.

[ScalarOps.lean](../../../lean-goose/ScalarOps.lean) follows the nine
iterations of each Go loop. Subtraction returns the exact difference
words and borrow from [the word model](../../../lean-goose/LimbAdd.lean).
Selection returns one complete operand when its control word is zero
or one. Addition is correct for a sum below 2n, which also covers the
last step of negation. Negating zero gives the intermediate n. Adding
zero then reduces it to canonical zero.

[ScalarMul.lean](../../../lean-goose/ScalarMul.lean) proves that
`scalar.mul` returns $ab \bmod n$ in ordinary scalar representation.
It calls [`mont`](../../../internal/curve/mont.go) twice. With
$R=2^{576}$, the first call computes $aR^2/R=aR$ modulo $n$. The
second computes $(aR)b/R=ab$ modulo $n$.

The [loop invariant](../../../lean-goose/Montgomery.lean) explains
why the final subtraction suffices. After $i$ words of $b$, the
accumulator $t$ satisfies

```math
2^{64i} t = a(b \bmod 2^{64i}) + qn, \qquad 0 \le t < a+n
```

for some integer $q$. Each round adds a multiple of $n$ that clears
the low word, then shifts down one word. Since $a<n$, we finish with
$t<2n$. The proof checks the two carries fit in one top word and the
masked subtraction returns a canonical scalar. It makes no timing
claim about the compiled instructions.
The [scalar parser](../../../lean-goose/ParseScalar.lean) checks the
order bound under the field equality premise.

[Wide.lean](../../../lean-goose/Wide.lean) splits a 98-byte input
into a 272-bit prefix $h$ and a 512-bit suffix $l$. Both are below $n$.
One Montgomery product with $2^{1088} \bmod n$ shifts $h$ left by 512
bits modulo $n$. Adding $l$ gives the residue of the big-endian integer
computed by the executable spec's `num`.

[Encode.lean](../../../lean-goose/Encode.lean) proves the translated
`field.bytes` and `scalar.bytes` implementations agree with `be 66`.
The first store writes the low sixteen bits of the top limb. After
$i$ loop iterations the last $8i$ bytes hold the low limbs in big-endian
order. Each iteration overwrites eight more bytes without disturbing
that suffix. The statement covers any nine words, so inputs above
528 bits lose the high bits exactly as in the Go conversion.

Combining these results gives the complete `ReduceWide` byte contract.
For every 98-byte input $b$, the returned 66 bytes equal
$\mathrm{be}_{66}(\mathrm{num}(b) \bmod n)$. The expansion callback and
the conversion of the result slice to a fixed array still need proofs.

The [reader proof](../../../lean-goose/Decode.lean) follows the two
loads in Go's `BigEndian.Uint16` after its bounds check. The
[limb model](../../../lean-goose/DecodeValue.lean) then reads eight
64-bit chunks from the end of the input. After $i$ reads the input
integer equals the value of the low limbs plus $2^{64i}$ times the
integer in the remaining prefix. At $i=8$ the prefix holds two bytes.

Why does `decode` compare the high limb with 511 and then check for
equality with the prime? The first check rules out every value at
least $2^{521}$. That leaves exactly one out-of-range value,
$p=2^{521}-1$. The theorem `canonical_words` proves this equivalence
for Lean arrays. The [Go loop proof](../../../lean-goose/DecodeLoop.lean)
tracks which limbs have been filled and restores ownership of the
entire slice after each read. Both rejection branches return a zero
array and `false`.

The [scalar parser](../../../lean-goose/ParseScalar.lean) subtracts
the group order $n$ from the decoded integer. A borrow means the
input was below $n$. This accepts zero and rejects the entire interval
$[n,p)$ that passed field decoding. The `AddScalars` proof follows both
parses through the Go method calls. If either fails, the caller gets
66 zero bytes and `false`. Otherwise it gets the big-endian encoding
of the sum modulo $n$ and `true`. These results all depend on the
same array equality rule as the infinity test.

The [lift proof](../../../lean-goose/Lift.lean) starts with a 66-byte
x coordinate and a separate parity byte. It checks field decoding,
rejects parity above one, and follows the calculation of
$u = (x^2-3)x+b$ and $y = u^{2^{519}}$ in the field. If $y^2$ differs
from $u$, the function returns the zero triple and `false`. Otherwise
the low bit of the first word selects $y$ or $-y$.

[Triple.lift_correct](../../../lean/PointBridge.lean) interprets those
same natural-number expressions over the P-521 field. Acceptance is
equivalent to the existence of a finite curve point with the requested
x coordinate and parity. For every such point the selected integer is
its canonical y coordinate. The Goose and mathlib builds check these
statements separately. The [67-byte parser](../../../lean-goose/ParsePoint.lean)
checks the compressed prefix by subtracting two in byte arithmetic.
Only tags 2 and 3 yield a valid parity. The proof requires array
equality and the 66-byte slice conversion.

[Compression](../../../lean-goose/Compressed.lean) rejects infinity
with 67 zero bytes and a false flag. For a finite point it first
converts to affine coordinates. Byte zero is two plus the low bit of
affine y. The proof separates this byte from the remaining slice
to show that copying all 66 bytes of x preserves the prefix.

[PublicKey](../../../lean-goose/PublicKey.lean) starts with a 66-byte
scalar and the initialized generator table. It rejects zero and
integers at least $n$. For a valid scalar $k$, the
[group theorem](../../../lean/PointBridge.lean) uses the order of
the generator to rule out $kG=0$ and identifies the two affine
residues used by compression. The Go proof assumes equality for
both named array types, `field` and `scalar`.
The [root method](../../../lean-goose/KeyMethods.lean) returns nil for
a nil receiver and preserves the caller's share of the private key
when deriving a public key. Excluding infinity for valid scalars
still uses the separate group theorem.

The same file covers both nil arguments and shared reads of non-nil
keys and signatures in `IsEqual`. The comparisons assume Go equality
for `[67]byte` and `[132]byte`, respectively. The
[HD node proof](../../../lean-goose/NodeKind.lean) uses the first
assumption to distinguish an all-zero key from a private key with a
zero prefix.

The [HD constructor](../../../lean-goose/PrivateNode.lean) checks
whether all 66 input bytes are zero. Under the corresponding Go
equality premise, zero returns a nil node and the specified error.
Otherwise the copy leaves the prefix byte zero, writes the input into
the remaining 66 bytes and preserves the chain code. The resulting
node passes `IsPrivate` under the 67-byte equality premise. A nonzero
input can still exceed the group order. The caller must supply a
reduced scalar.

For `NewMaster`, a seed shorter than 32 bytes or longer than 64 bytes
returns a nil node and the specified seed length error. This proof
needs no array equality. For [accepted lengths](../../../lean-goose/Master.lean),
`wp_newMaster` traces the single seed field through the 162-byte
expansion under `hd/master`. It relates both arrays to `Spec.split`,
rejects the zero scalar encoding and preserves the seed. This path
requires the callback contract, 64- and 98-byte conversions and equality
for the 66-byte scalar encoding.

[`wp_master_trace`](../../../lean-goose/MasterWire.lean) recovers
the length from the seed slice and handles both error cases and
success in one rule. This combined rule carries the assumptions of
the valid-length branch. [`master_exact`](../../../lean/MasterExact.lean)
shows that the same trace yields the draft's `master` result.
It uses the scalar bound from wide reduction to show that testing
66 zero bytes agrees with testing the decoded integer for zero.
`master_path` starts a private walk from the returned bytes. It
requires a trace for each attempted child and 32-bit indices.
The empty path returns the original scalar encoding and chain code.
[`master_walk`](../../../lean/MasterWalk.lean) includes constructor
failure and matches the executable draft after dropping the failing
index. A successful root requires traces for the attempted steps.

The [Derive rules](../../../lean-goose/ChildCalls.lean) keep the
parent and connect the Go return value to a child trace. Normal
private derivation requires a valid scalar and a finite parent point.
Hardened private derivation takes the original nonzero bytes directly.
A hardened public request returns the specified error before expansion.

Why can we apply the rules again? [`shake_size`](../../../lean/HDWidth.lean)
counts the bytes emitted by the Lean squeeze loop across block
boundaries. Splitting 162 bytes at offset 98 leaves 64 bytes for the
chain code. `master_ready` and `private_ready` recover the scalar
width, nonzero encoding, range and finite point for each successful
private result. `public_ready` recovers a nonzero prefix and 66 bytes
of x-coordinate. This argument uses the draft profile. Go still
relies on the expansion contract for `SumSHAKE256`.

The [watch-only proof](../../../lean/PublicAll.lean) removes the
need to supply a discrete logarithm for a public parent. The generator
has order $n$ and the curve has $n$ points, so the multiples indexed
by $0$ through $n-1$ cover the group. Both decoders can only accept
an encoding of a finite point. This reduces accepted inputs to
`publicTrace_exact`. For any other fixed-width input both decoders
reject. `public_walk_bytes` applies this argument along a path and
includes hardened rejection. The Go rule for public parents requires
a nonzero tag. Go rejects an all-zero key first. A zero tag on any
other key selects the private branch.

[`account_branches`](../../../lean/AccountPath.lean) joins the two
cases. A successful private prefix supplies the account bytes.
The proof derives their scalar range and key width, then starts the
watch-only branch from the draft's `neuter` of that account. Given
traces for the normal branch on both sides, it shows agreement with
the draft walk from the original seed.

[`watch_account`](../../../lean/AccountKey.lean) instead starts
the public branch with the supplied compressed bytes. The private
prefix establishes the scalar range and finite point required by
[`normal_input`](../../../lean-goose/HDWire.lean). For those inputs,
the `NodePublic` result of [`wp_neuter`](../../../lean-goose/NodePublic.lean)
gives the same compressed bytes for every normal index. `account_key`
identifies them with the draft's public account key. Index zero in
the proof just instantiates this property. No child is derived there.
The Go and mathlib implications still replay in separate builds.

The [HD accessors](../../../lean-goose/NodePublic.lean) keep the
parent intact. A zero prefix sends the scalar through `PublicKey`.
Other prefixes pass through as stored. `Neuter` copies the chain code
into a separately owned node. `ECPubKey` also parses the point, so it
can reject bytes that `Neuter` merely copies. `ECPrivKey` requires the
private tag, excludes the all-zero node and checks the scalar range.
All four proofs include nil receivers.

The [infinity test](../../../lean-goose/Parameters.lean) proves the
translated method returns the result of comparing Z with the zero array.
It assumes `go.IsStrictlyComparable field.ty field`, the Go equality rule
for the nine-word array. This extra premise remains open.

The [scalar bit proof](../../../lean-goose/ScalarBit.lean) covers
the translated `scalar.bit` method. For any nine words and any index
i from 0 through 520, its result is ⌊decodeWords(xs)/2ⁱ⌋ mod 2.
The proof relates signed Go division to the limb index, establishes
the array bound and reads that word through the Go memory model.
It then connects the shift and mask to the full little-endian integer.
Callers still have to establish the index bound.

The [signed digit proof](../../../lean-goose/SignedDigit.lean) covers
`signedDigit` for any nine words, offsets from 0 through 520 and
incoming carry 0 or 1. At offsets 60 through 63 within a limb, the
second read supplies the high bits. The proof establishes the bounds
on both reads and shows that OR combines disjoint bits. The resulting
magnitude and carry use the same [definitions](../../../lean/Spec.lean)
as the [generator recurrence](../../../lean/FixedBase.lean).

[The fixed-base lookup proof](../../../lean-goose/Lookup.lean) covers
magnitudes 0 through 16 and either sign bit. In a row of sixteen points
with nine-limb coordinates and canonical Y, `wp_lookupBase` shows that
the scan preserves the row. Magnitude $d>0$ selects slot $d-1$, and
zero selects infinity. The sign loop selects $Y$ or $-Y \bmod p$.
Even a negative zero digit represents infinity.

Given a row encoding the model's sixteen positive multiples,
`wp_signed_row` connects the output coordinates to
[`Triple.signedRow_correct`](../../../lean/PointBridge.lean). The
caller supplies one row and retains ownership after the lookup.

[BuildRows.lean](../../../lean-goose/BuildRows.lean) proves that a call
to `buildRows` returns an owned 105-row table. Each row contains the
first sixteen positive multiples of its base. Doubling the last slot
produces the next base. [`generatorPower_correct`](../../../lean/PointBridge.lean)
shows that row $i$ starts at $32^i G$.

[Initialize.lean](../../../lean-goose/Initialize.lean) proves the
translated curve initializer with Perennial's linked `math/bits`,
`sync/atomic` and `encoding/binary` initializers. The external SHA-3 package initializer
has a separate contract, `SHA3InitSpec`. It must preserve initialization
ownership and return the package predicate. This is an assumption in
the curve, root, HD and Schnorr initialization proofs. Once all imports finish,
`wp_curve_init` constructs that predicate and calls `wp_buildRows`.
It stores the returned pointer in `generatorRows` and converts exclusive
ownership of the pointer and table into persistent read permissions.
A later call to the initializer recovers the same predicate, `curveReady`.

The theorem assumes Perennial's initialization token and a package map
that assigns `curveReady` to the curve package and satisfies the four
import contracts. The ordinary arithmetic predicate alone does
not authorize table reads. The existing `GetIsPkgInitProp` instance
for the curve names the weaker predicate. Callers that use `mulBase`
must adapt their package map to carry `curveReady` through their own
initializers.

[KeyInit.lean](../../../lean-goose/KeyInit.lean) proves this step for
the root, BIP32 and Schnorr packages. Each initializer uses the same
package map. The caller supplies the initialization token, the entries
for the four packages and the standard library import contracts.

[MulBase.lean](../../../lean-goose/MulBase.lean) uses a share of the
global pointer and a table satisfying `built ts 105`.
Each iteration reads one row, adds the selected signed multiple and
restores ownership. The postcondition gives back both the pointer and
the table. [`mulBase_correct`](../../../lean/PointBridge.lean) interprets
the resulting coordinates for $0 \le k < 2^{521}$. After $i$ rows the
accumulator $R_i$ and incoming carry $c_i$ satisfy

$$
R_i + (\lfloor k/32^i \rfloor + c_i) (32^i G) = kG.
$$

At $i=105$ the quotient and carry vanish. The theorem `wp_mulBase_ready`
uses the persistent table established by `wp_curve_init`.

The [transcript framing proof](../../../lean-goose/Frame.lean)
follows the call to `binary.BigEndian.AppendUint64` through the
standard library's translated byte shifts and append. Given a
destination with owned spare capacity and a separate readable input,
`wp_frame` returns the previous bytes followed by
[`P521.Spec.frame`](../../../lean/Spec.lean) of that input. The eight-byte
prefix counts the input bytes only. The caller retains its input share
whether append reused the backing array or allocated a new one.
This is a partial correctness result. Perennial models signed length
overflow in append as divergence. Both lengths fit when
`len(dst) + 8 + len(data) < 2^63` in mathematical integers.
The proof establishes the bytes on return and leaves termination
and allocation success open.

[Expand.lean](../../../lean-goose/Expand.lean) follows the domain string,
profile identifier and purpose through the three calls to `frame`.
The requested byte count follows as one big-endian word. After $j$
iterations, the buffer contains this header followed by the first
$j$ framed fields in order. The proof returns the caller's shares of
both the slice headers and their contents. An empty list leaves just
the header. An empty field adds eight zero bytes.

The proof requires a nonnegative Go size and byte encodings of the
profile identifier and purpose that agree with the Lean strings.
`ExpansionSpec` requires the supplied function to return an owned
slice containing exactly the selected primitive's output and the
requested number of bytes. Under that assumption, `wp_expand` gives
[`Spec.derive`](../../../lean/Spec.lean). The callback contract for
Go's SHAKE256 remains open.

The [slice conversion premise](../../../lean-goose/HashScalar.lean)
`SliceArraySpec` covers a Go expression such as `[98]byte(stream)`
when the input has exactly the required length. It requires the
resulting array to contain those bytes in order and the source to
remain readable. This operation has its own translated `Convert`
instruction. Earlier proofs about slicing an array, calling `copy`
or comparing two arrays do not discharge it.

With that premise and the expansion contract, `wp_hashScalar`
connects all 98 output bytes to [`Spec.hash`](../../../lean/Spec.lean).
The [HD split proof](../../../lean-goose/Split.lean) instead follows
one 162-byte request. It establishes the two slice bounds, reduces
only the first 98 bytes and returns the final 64 unchanged.

[Point parsing and signature validation](../../../lean-goose/ParsePoint.lean)
require the 66-byte conversion plus array equality. A compressed
point needs tag 2 or 3, a canonical x and a successful square root
check. The signature validator only checks the ranges of the two
integers. It skips the response when the first coordinate fails.
[X-only serialization](../../../lean-goose/XOnly.lean) needs neither
premise. It returns nil for a nil key or zero prefix, otherwise the
66 bytes following the prefix.

The [public parser proofs](../../../lean-goose/ParseKeys.lean) split
each API at the first length check. An incorrect length returns a nil
pointer and the corresponding error text without reading the bytes.
At the expected length the proofs preserve the caller's share and
track the copied array into a fresh key or signature on success.
These paths assume the relevant slice conversions and array equality.

* A private key represents an integer strictly between zero and $n$.
  The `bytes_zero` lemma relates the all-zero array test to the
  big-endian integer, including leading zero bytes.
* A compressed key must pass the prefix and lift checks. The x-only
  parser supplies prefix 2 and delegates to that same parser.
* A signature must have $r < p$ and $s < n$. This check alone says
  nothing about the message or the signature equation.

The [key pair wrapper](../../../lean-goose/KeyPair.lean) returns two
nil pointers for a rejected input. For an accepted input, the proof
connects the owned private key to the compressed output of fixed-base
multiplication. Excluding infinity still uses the separate group result.

The [Schnorr challenge proof](../../../lean-goose/Challenge.lean)
follows the variadic call to `hashScalar`. Its three slice headers
refer to the 66-byte nonce coordinate, 66-byte verification key and
message in that order. The proof requires full ownership of the message
bytes and returns it unchanged. It depends on the expansion callback
and the 98-byte slice conversion.

The [internal Schnorr verifier](../../../lean-goose/Verify.lean)
first lifts the public key to the even point and checks $r < p$ and
$s < n$. A failure returns false before the challenge call. On success,
`wp_verify` follows the two scalar multiplications, negation and addition.
It returns the message unchanged on every path. This result assumes the
expansion callback, 66- and 98-byte conversions and equality for field
elements and 66-byte arrays.

The [public verifier](../../../lean-goose/VerifyPublic.lean) calls
`SerializePubKey` before it checks the receiver. Separate proofs cover
a nil key or signature. For non-nil inputs, a zero key tag returns false.
Otherwise the wrapper drops the tag and invokes the internal verifier
with the SHAKE256 profile. The proof restores ownership of the public
key, signature and message and retains the internal verifier's assumptions.

For a 66-byte key coordinate and a 132-byte signature,
[`public_verify_iff`](../../../lean-goose/Verify.lean) relates the exact
return expression of `wp_public_verify` to a nonzero tag and
[`Triple.accepts`](../../../lean/PointModel.lean). Go splits the
signature after byte 66. The challenge uses the original first half,
including leading zeros.

[`accepts_correct`](../../../lean/PointBridge.lean) proves both
directions of the acceptance rule in mathlib. The key coordinate must
be below $p$ and lift to an even point $P$. With $r < p$ and $s < n$,
the verifier accepts exactly when $sG-eP$ is finite, has even $y$
and encodes its $x$ as the original bytes of $r$. The challenge $e$
uses the same profile and message in both proofs. Goose and mathlib
check the shared predicate in separate builds. The Go assumptions
above still apply.

The [generator addition proof](../../../lean-goose/AddGenerator.lean)
covers both decoders, including a zero tweak. It returns the compressed
sum on success and checks the failure result for malformed inputs or
a sum at infinity. It requires field equality and 66-byte conversion.

The [message binding proof](../../../lean-goose/BindMessage.lean)
covers `SigningGroup.Bind` for any message, including an empty slice.
The result preserves the profile, roster, coefficients, list digest
and aggregate key. The caller retains its input share and receives
ownership of the copied bytes. This statement covers the copy itself.
The callback proof below tracks when the copy occurs and which
call consumes the nonce under exclusive ownership.

The [Schnorr normalization proof](../../../lean-goose/EvenKey.lean)
starts with a canonical scalar and the initialized generator table.
It follows fixed-base multiplication and affine conversion. The low
bit of the affine y coordinate selects the original scalar for even y
and its negation modulo $n$ for odd y. The x coordinate is encoded in
66 bytes. The byte calculation includes zero. Interpreting the result
as an even lift requires a nonzero scalar and the separate
[group argument](../../../lean/PointBridge.lean).

The [MuSig2 response proof](../../../lean-goose/Partial.lean) takes
canonical nonce scalars $k_1,k_2$, secret $d$, adjusted weight $a$,
binding coefficient $b$, challenge $e$ and parity bit $u$. Put
$k=(k_1+b k_2)\bmod n$. The returned scalar is canonical and equals

$$
s_i=((-1)^u k + e a d)\bmod n.
$$

The adjusted weight already accounts for aggregate key parity.
Only the nonce term changes sign here. The round proof derives the
binding coefficient, challenge and parity for an existing group.
The [group proof](../../../lean-goose/Group.lean) computes the roster weights.

The [signature encoding proof](../../../lean-goose/Signature.lean)
splits the 132-byte destination into equal halves and tracks both
copies. The first half preserves the supplied coordinate bytes.
The second contains the low 66 bytes of the response in big-endian
order. Validating either input belongs to the caller.

The [chain code proofs](../../../lean-goose/ChainCode.lean) cover the
nil receiver and a caller holding a share of an extended key.
`ChainCode` returns nil in the first case. In the second, the caller
retains the key and receives full ownership of a separate 64-byte
slice containing the stored chain code. This proves the copy contract.
The master node uses the last 64 bytes from the expansion.

The [child derivation proofs](../../../lean-goose/Derive.lean)
cover nil and zero parents, a hardened request from a public parent,
normal derivation and hardened private derivation. Both normal paths
hash the compressed key. The hardened path borrows only the 66-byte
scalar after the padding byte. The [index proof](../../../lean-goose/ChildIndex.lean)
connects Go’s big-endian append to $\mathrm{be}(4,i)$, including bit 31.

For each split, the proof tracks the tweak and child chain code and
returns ownership of the parent unchanged. It follows private addition
through zero rejection and public addition through compression failure.
The statements assume expansion, array equality and slice conversion.

The [point proof](../../../lean/HDPoint.lean) starts with a nonzero
parent scalar below $n$ and a common tweak $t < n$. It encodes the
parent coordinate in 66 bytes and lifts it using the original parity.
`child_agreement` shows that adding $tG$ produces exactly the same
compressed bytes as multiplying the generator by $(d+t) \bmod n$.
A missing encoding corresponds exactly to a zero child scalar. The
theorem permits $t=0$ and starts after the split.

The [HD byte proofs](../../../lean/HDBytes.lean) use the tweak and
chain bytes in the postconditions of `wp_derive_hardened` and
`wp_derive_normal`. The 98-byte prefix reduces below $n$, so its
66-byte encoding always decodes to that same scalar. For a hardened
child, re-encoding the parent recovers its original 66 bytes.
`hardened_child` therefore recovers the exact scalar and chain from
`Spec.child`, including the zero scalar that Go rejects.

For a normal child, `normal_child` uses the compressed parent from
the projective model. It checks the chain bytes, the child point
and the equivalence of a missing public encoding and an all-zero
private encoding. The [oracle proof](../../../lean/OracleLoop.lean)
establishes that both algorithms produce the same compressed parent
for every nonzero scalar below $n$. Thus `normal_agreement` recovers
the scalar and chain code of `Spec.child` for a normal index.

For a private parent, [`private_child_trace`](../../../lean-goose/HDWire.lean)
consumes the `childResult` postcondition of either derivation path.
It keeps ownership of the returned node or the error and records
the [split and output bytes](../../../lean/HDTrace.lean). A hardened
index selects the original scalar bytes. At a normal index,
`normal_input` takes a valid scalar and a finite parent multiplication
and proves that the accessor succeeded with the compressed point.
`Triple.publicKey_correct` supplies finiteness in the curve model.

For a 66-byte parent scalar in $[1,n)$,
[`privateTrace_exact`](../../../lean/HDExact.lean) proves that a zero
child gives no node. Otherwise the child contains the 66-byte scalar
and chain code from `Spec.child`. These implications still run in
separate builds.

For a public parent, [`public_parent_input`](../../../lean-goose/PublicWire.lean)
shows which bytes enter the normal transcript. The same file proves
that `childResult` yields the [public trace](../../../lean/PublicTrace.lean)
and either a new node or a public child error. The trace subtracts two
from the prefix in byte arithmetic before choosing the ordinate.

Suppose the parent bytes encode $dG$ for $0 < d < n$. At a normal
index, [`publicTrace_exact`](../../../lean/PublicExact.lean) proves
that the node contains the compressed point of the `Spec.child`
scalar and the same chain code. It returns no node exactly when that
scalar is zero. The witness $d$ is only used in the proof. Public
derivation takes the compressed key and chain code.

[`neuter_path`](../../../lean/HDPath.lean) composes these results over
a list of normal indices. Each step takes the previous child bytes
and chain code. A successful step yields a valid parent for the next
one. If the scalar becomes zero, both walks stop without a child.
`public_hardened` rules out a successful public walk containing any
hardened index. These statements assume the step traces and cover
the final result. The [executable walk proof](../../../lean/DraftHD.lean)
also retains the index. It recovers the parent from the compressed
encoding, then shows that adding the tweak point gives the public
key of the private child. Both walks return the same index on the
first cancellation. A wallet's path parser remains outside this proof.

The draft also specifies a binary envelope. [`node_export`](../../../lean/Envelope.lean)
checks when the encoder succeeds, including the root metadata rule,
index and depth bounds, and validation of private and public keys.
`node_roundtrip` proves that importing any successful export recovers
all five fields. Conversely, `node_canonical` proves that re-exporting
a successful import reproduces the original 147 bytes. The private
padding byte and public point prefix determine the kind byte, which
the parser does not return separately. These results concern the
executable draft only.

[`normal_traces`](../../../lean/HDTotal.lean) constructs both walks
from a valid parent and a normal path. Each step supplies the compressed
parent and the tweak and chain code derived from a single expansion.
If the sum cancels the parent, both walks end there. Together with
the path theorems, this gives existence and uniqueness of the modeled
results. Termination of a Go caller remains outside this claim.

The [key](../../../lean-goose/KeyBytes.lean) and
[signature](../../../lean-goose/SignatureBytes.lean) serialization proofs
give the caller full ownership of the stored bytes with length and
capacity 66, 67 and 132 for private keys, compressed keys and signatures
respectively. These value receivers also serialize zero values. The
proofs say nothing about whether a parser accepts those bytes.

### MuSig2 session state

The [MuSig2 initializer](../../../lean-goose/SessionInit.lean)
calls the linked initializers for its seven imports and preserves
the curve table in `musigReady`. It inherits the SHA-3 initialization
assumption from the curve package.

The [option proofs](../../../lean-goose/SessionOptions.lean) distinguish
what each closure captures. `WithKnownSigners` keeps a slice header.
`WithMessage` keeps the address of a private 32-byte copy and preserves
the reader. `WithNonceReader` preserves the message pointer. In Schnorr,
[`CustomNonce`](../../../lean-goose/CustomNonce.lean) copies its 32 bytes
on each application. None of these proofs establishes freshness.

The [session reads](../../../lean-goose/SessionRead.lean) return ownership
of both the session and its shared round. `FinalSig` reads a pointer.
The [cache proof](../../../lean-goose/CachedSignature.lean) connects
the returned pointer to the signature stored by a successful combination.
For a count starting at one and below the roster length, `peer_bounds`
shows that the selected index lies in the roster and skips the local
slot. `peer_distinct` shows the selected indices increase strictly.
The [nonce proof](../../../lean-goose/PublicNonce.lean) assumes the
local slot contains two 67-byte commitments. It returns their 134 bytes
in order and preserves the roster. [`wp_pending_nonce`](../../../lean-goose/PendingNonce.lean)
uses the local slot established by the constructor and preserved by
registration. Reading the public pair leaves the callback available.

### Registering a peer nonce

The pinned Perennial package declares `slices.Index` and
`slices.Contains` without their bodies. We [generate both bodies](../../../lean-goose/SearchCode.lean)
from the local Go standard library. Replay compares the two definitions
and imports the existing Perennial package for its types, names and
initializer. The [lookup proofs](../../../lean-goose/Search.lean)
assume the Go function names resolve to those generated bodies and
that Go equality agrees with equality of the element values.
`wp_slice_index` proves that every earlier element differs from the
query, or that the entire slice lacks the query when the result is
$-1$. `wp_slice_contains` uses that result to prove membership.

The [registration proof](../../../lean-goose/Register.lean) starts
with a count between one and the roster length, inclusive. It assumes
ownership of the session, round and nonce list. It also needs the
67- and 66-byte slice conversions and equality for field elements
and nonce pairs. A full roster returns an error before reading the
commitments. Otherwise Go validates the two compressed points and
uses `slices.Contains` to reject a duplicate pair. Each error preserves
the list and count.

Success writes exactly one pair at the peer index and increments the
count. The returned flag says whether that increment filled the roster.
[`NonceRoster.next_empty`](../../../lean-goose/Roster.lean) proves that
before each successful store the destination holds the zero pair.
Session construction initializes every future peer slot. The strict
ordering of the peer indices keeps later slots untouched. The [three-signer test](../../../protocols_test.go) checks
both malformed prefixes, duplicate registration and a full roster
before completing a signature.

### What a failed signing attempt consumes

A copy of `Session` still points at the same round. The
[signing proofs](../../../lean-goose/Consume.lean) follow the write
that clears `finish` in that round before Go checks the nonce count.
They assume serialized access and ownership of the session and round.

* If `finish` was already nil, `wp_sign_consumed` returns the exact
  reuse error.
* If the nonce count differs from the roster length, a live callback
  is cleared. `wp_sign_incomplete` returns the incomplete-set error.
* With a live callback, a full roster and an in-bounds share index,
  `wp_sign_ready` handles both possible callback outcomes. Failure
  preserves the shares. Success binds a copy of the message, writes
  the local response and sets the share count to one.

[`wp_bound_mismatch`](../../../lean-goose/PendingNonce.lean) covers a
full pending roster and a message different from the one fixed before
nonce generation. The callback fails and leaves the response slots
untouched. A second attempt takes the consumed branch.

On every returning path the round has a nil callback. For callers
that know the result in advance, `wp_sign_ready` takes `FinishOnce`.
The more general `wp_sign_relation` lets the callback determine its
result during the call. Both proofs return the nonce roster unchanged.

[`wp_sign_from_start`](../../../lean-goose/SignFromStart.lean)
uses the relation proved for the actual callback returned by `Start`.
The caller supplies that callback's resources, a valid weight at the
signer slot, fixed-width nonce pairs and the matching public session
state. The public proof returns the response equation on success or
the failure condition on error. A later combination proof also needs
its own share of the keys and weights. The [roster invariant](../../../lean-goose/Roster.lean)
starts with the matching signer, successful nonce output and slice
length from session construction. A successful registration preserves
the local pair and each earlier peer slot. The new pair differs from
all of them. A failed registration leaves the roster unchanged.

When the count equals the roster length, `NonceRoster.full` identifies
the registration count for every nonlocal slot. `sign_inputs` supplies
the nonce widths and share index bound for an equally sized share
slice. These are facts about the list updates in the Go proofs.

[`freeze_roster`](../../../lean-goose/SignRoster.lean) turns ownership
of the public keys and coefficients into permanent read access.
`wp_sign_roster` uses that access and the callback contract for the
same permissions. It preserves both lists on success and failure.
On success the local response occupies the signer's slot. A failed
attempt consumes the callback and leaves the response list unchanged.
The proof starts with a full nonce list and a live callback.

### From context construction to signing

[`context_roster`](../../../lean-goose/ContextRoster.lean) starts with
the successful postcondition of `NewContext` and 67-byte input keys.
It recovers the sorted or original order, matching local signer,
equal slice lengths and a canonical coefficient at every position.
The group keeps its own copy of the keys. Freezing that copy and the
weights lets the callback and collector read both lists.

[`new_round_roster`](../../../lean-goose/OpenRound.lean) takes the
successful nonce generation branch of `NewSession`. Its pending
round owns the callback, the original message, the nonce list and
the empty response slots. The hash inputs distinguish a preprocessed
nonce from one generated with a known message.

[`wp_register_pending`](../../../lean-goose/PendingRegister.lean)
preserves this state on rejection. On success it also records the
peer pair and the new count. Once the nonce list is full,
[`wp_sign_pending`](../../../lean-goose/PendingSign.lean) consumes the
callback and returns the nonce order needed by the collector. On
success the response list starts with one occupied slot. These rules
apply to sequential calls with exclusive session ownership.

[`wp_start_collection`](../../../lean-goose/Collection.lean) packages
a successful `Sign` result for the first `CombineSig` call. The session
now owns the bound message, the completed nonce roster and the local
response in its signer slot. The callback is nil and the cache is empty.

Given room for a peer, `wp_submit_collection` appends the submitted
bytes to the arrival history. An intermediate call returns false with
no error and restores the same invariant for the next peer. That return
says nothing about the validity of the new response. Only the last call
produces the full roster and the result used by `terminal_collection`.
The caller still has to supply peer responses in signer order.

### How Go constructs a signing session

[`wp_newSession`](../../../lean-goose/NewSession.lean) follows the
option functions in order. The last reader and message settings win.
A missing reader fails before any read. If `io.ReadFull` fails, the
constructor returns its error and a nil session. The reader contract
tracks the bytes consumed even on failure. It makes no freshness claim.

With 32 bytes available, Go copies a supplied message before `Start`.
Omitting the message selects the preprocessing domain. The proof
requires an initially empty group message and returns the context
with that message intact. Both a signer mismatch and failed nonce
generation return an error without exposing a session.

On success the local slot contains the new pair. Every other slot and
every share starts at zero. The counters start at one nonce and zero
shares. The final signature pointer is nil. The proof returns the
callback contract from `Start` for use by `Sign`. The local store is
in bounds because the context and group rosters have equal lengths.
The theorem assumes this equality, the setter and reader contracts,
expansion, array comparison and slice conversion.

### How Go generates a key and signs a message

[`wp_new_private`](../../../lean-goose/NewPrivateKey.lean) follows
one call to `io.ReadFull`. A nil reader fails before that call.
On failure Go returns a nil key and the error from `io.ReadFull`. With 66 bytes
available, Go keeps only the low bit of the first byte and passes the
candidate to `ParsePrivateKey`. Zero and values at or above the order
fail without a retry. This proof assumes the caller's reader contract.
It makes no claim about the entropy of the returned bytes.

[`wp_profile_sign`](../../../lean-goose/Sign.lean) checks the
secret before computing the even representative. After $j$ iterations
of the masking loop, exactly the first $j$ bytes equal the serialized
representative XOR the auxiliary expansion. The remaining bytes
retain their original values. The proof relates the completed buffer
to the bytewise XOR in the [Schnorr draft](../specs/schnorr.md).

A zero nonce fails. Otherwise Go normalizes the nonce, computes the
challenge and serializes the response. The final verifier sees those
exact bytes. A failed self-check returns an all-zero signature and
false. The proof assumes expansion at 66 and 98 bytes, fixed-array
equality and slice conversion.

The [response proof](../../../lean/Response.lean) starts from two
`evenEncoding` relations, one for the secret and one for the nonce.
For each nonzero scalar below $n$, `even_correct` shows that the signed
scalar generates the even point with the original $x$ coordinate.
`num_be` proves that decoding a big-endian value recovers it when it
fits the chosen width. Thus the verifier recovers both coordinates
and the response scalar from their 66-byte encodings.
`response_accepted` applies the group equation to those bytes. It
covers every message and expansion profile.

[`signResult_trace`](../../../lean-goose/SignWire.lean) takes the
`signResult` postcondition shared by the public and internal proofs.
Each `EvenResult` supplies the corresponding scalar and x bytes. The
proof splits the exact candidate at byte 66 and applies the verifier
equivalence to those halves. The [shared predicate](../../../lean/SignTrace.lean)
keeps both outcomes of the self-check, including the error path.

[`signTrace_exact`](../../../lean/SignExact.lean) shows that the
computed response always passes that check in the model. For a
non-nil signing key, a failure occurs exactly when the secret is
zero or at least $n$, or the nonce reduces to zero. On success the
two 66-byte halves satisfy `Triple.accepts` and concatenate to the
bytes returned by `Spec.schnorr`. Goose and mathlib check these
implications separately against the same predicate. The theorem
makes no claim about a hardware fault during signing.

[`wp_sign_public`](../../../lean-goose/SignPublic.lean) handles a
list of options satisfying the [`CustomNonce` contract](../../../lean-goose/CustomNonce.lean).
The last option supplies the 32 auxiliary bytes. An empty list
selects all zeros. A nil key fails before applying any option.

The [public postconditions](../../../lean-goose/SchnorrResult.lean)
relate the calls directly to the predicates used by the curve proofs.
For a non-nil key, `wp_public_sign_trace` returns a `signTrace` with
either the exact bytes at the result pointer or no bytes and the
signing error. For non-nil inputs of the expected widths,
`wp_public_accepts` proves that the returned boolean is true exactly
when the key tag is nonzero and `Triple.accepts` holds for the two
halves of the signature. The two builds still run separately.

The [checked draft](../../../lean/DraftVerify.lean) connects both
predicates to the algorithms printed in the Schnorr proposal.
`verify_iff` covers every 66-byte public key and pair of 66-byte
signature halves. A failed lift or scalar check precludes acceptance.
Both verifiers compute $sG-eP$ and require a finite point with even
$y$ and the supplied nonce coordinate. For a 66-byte secret and
32-byte auxiliary input, `trace_checked` equates the modeled signing
result with `signChecked`, including failure.

### How the verifier prepares a batch row

[`wp_prepareEquation`](../../../lean-goose/Prepare.lean) splits the
signature into two 66-byte halves. Go checks $s < n$ first, then
lifts the public key and $r$ to points with even $y$. Failure at any
step returns a zero equation and false. On success, `RowEncodes`
relates both points, $s$ and the challenge computed from $r$, the key
and the message to the returned Go struct. Both outcomes preserve
the message slice. This step assumes field equality, slice conversion
and the 98-byte expansion contract.

[`row_iff`](../../../lean/BatchInput.lean) proves that an equation
with the two even points, decoded response and same challenge is valid
exactly when `Triple.accepts` holds. The proof uses uniqueness of the
even lift. Encoding the decoded nonce coordinate at the original
66-byte width also recovers its leading zeros. `prepare_rejects`
covers an out-of-range response or failure of either lift.

[`prepareRow_exact`](../../../lean-goose/RowWire.lean) maps the
result of Go row preparation to [`Batch.prepare`](../../../lean/RowModel.lean).
For a 66-byte nonce coordinate,
[`prepare_exact`](../../../lean/RowExact.lean) identifies both
projective points and bounds both scalars on success. It gives the
individual verification equivalence for any later weight. A missing
row rules out individual acceptance. These two proofs run in the
separate Goose and mathlib builds.

The [weighted check](../../../lean-goose/WeightedRows.lean) consumes
prepared rows and 66-byte coefficients. It requires fewer than
$2^{62}$ rows so the doubled capacity fits a signed Go integer.
An empty batch, mismatched lengths or a coefficient outside
$[1,n)$ yields false. For every accepted prefix the scalar sum
contains $a_i s_i$ modulo $n$ for each row. The term list contains
the corresponding nonce with weight $a_i$ and public key with weight
$a_i e_i \bmod n$. The final comparison uses both projective cross
products. This proof assumes field and scalar array equality.

[`wp_multiScalar`](../../../lean-goose/MultiScalar.lean) follows
all 131 windows for canonical terms. The outer loop reads a four-bit
digit from one limb at a time. The first window skips doubling.
Each later window doubles the accumulator four times.

Within a window, a clear flag means no point has entered the bucket.
An occupied bucket can still sum to infinity. The proof tracks this
distinction and the running sum while visiting buckets 15 down to 1.
It uses field equality to justify skipping additions at infinity.
The returned point encodes `scanTerms`, the projective recurrence.

### How the stored equations determine the result

After the last successful draw,
[`successful_batch`](../../../lean-goose/WeightWire.lean) uses
`prepared` and `BatchResult` from the public postcondition. It
recovers a prepared input for every weighted row and checks the
coefficient bounds, including the first coefficient of one. The
[shared check](../../../lean/WeightModel.lean) keeps the nonce and
key terms in order and compares both cross products.

[`prepared_batch_exact`](../../../lean/WeightExact.lean) derives the
point representations from preparation and applies the weighted
equation. For these coefficients, the returned Boolean is true
exactly when the weighted residuals sum to zero. Goose and mathlib
check the two implications in separate builds. A zero sum alone
does not establish that every signature is valid.

[`draft_prepare`](../../../lean/DraftBatch.lean) identifies each
fixed-width draft equation with the affine version of the shared
preparation result, including rejection. For a completed sample,
`batch_agrees` compares the executable draft with the projective
check. It requires a position-by-position match between inputs and
rows, with the first weight set to one and the remaining weights
in draw order.

[`ordered_batch`](../../../lean-goose/BatchOrder.lean) supplies
those positions by indexing the zipped Go rows and coefficients.
[`wp_batch_return`](../../../lean-goose/BatchReturn.lean) applies
the public rule to batches of at least two items, with the same
size bound and reader contract. Its separation logic precondition
requires separate ownership of the keys, signatures and message
buffers. Repeated byte values are allowed. Reusing the same key or
signature pointer in several positions is tested in Go but remains
outside this ownership proof.

A nil key, a zero key tag or a nil
signature can reject the batch before any read. There is no wire
encoding for a missing object, so the rule keeps this case separate.
For wire inputs [`many_exact`](../../../lean/BatchOutcomeExact.lean)
interprets the [return trace](../../../lean/BatchOutcome.lean).

* A malformed equation yields `some false` and consumes no draws.
* With all rows prepared, a missing reader yields `none` with no
  draws. A short read adds the partial string, even an empty string
  at EOF. A rejected coefficient adds the entire 66-byte draw.
  Both failures yield `none` and Go returns false with an error.
* A complete set of accepted draws yields `some ok`, where `ok` is
  the result of the weighted check.

The reader state advances by the concatenation of these byte strings.
The original `wp_batch_many` rule also retains the specific error
and the caller's reader evidence.

For every complete 66-byte draw, `mask_exact` identifies the first
byte mask with reduction modulo $2^{521}$. `sample_exact` covers
both acceptance and rejection of that value. With all reads
successful and all draws accepted, the [shared transcript](../../../lean/BatchDraws.lean)
retains the original draw bytes. `ordered_result` then proves that
the executable draft returns the same boolean as the weighted
check. These remain separate Goose and mathlib implications.

[`single_failure`](../../../lean/BatchSingle.lean) counts failed
individual verifications by input position. The first weight is one.
Each later weight comes from a successful call to `coefficient`, so
it is positive and below the group order. A nonzero residual times
any of these weights stays nonzero. With at most one failing item
the weighted result therefore agrees with checking every item, even
when several signatures are identical. This argument needs no
probability assumption and makes no claim about multiple failures.

For several failures, [`ordered_bound`](../../../lean/BatchBound.lean)
uses the actual rows and shows that the observed boolean is the
cancellation test at the recorded weights. It counts assignments
of the remaining coefficients with the first weight fixed at one.
If a sampled position has a nonzero residual, overwrite its weight
with any legal value. An accepting assignment can be recovered from
the other positions by uniqueness, and the overwritten position
stores the extra value. This injection gives the factor of $n-1$.
When only the first residual is nonzero there are no accepting
assignments.

[`sample_iff`](../../../lean/BatchMask.lean) characterizes every
66-byte input yielding a given legal coefficient. The inverse reads
the upper seven bits by dividing the big-endian integer by $2^{521}$.
`assignment_count` counts the independent choices of those bits at
each position. `byte_bound` applies the same factor to the accepting
set and the set of all successful draws. This counts ordered tuples
of complete byte strings. It makes no claim about the distribution
of bytes from an arbitrary reader or the likelihood of a read error.

[`draft_bound`](../../../lean/DraftCount.lean) counts the results of
`batch shake` directly. Fix a list of $k+1$ items that all parse and
include at least one signature that fails individual verification.
Keep the equations in order and vary only the $k$ reader draws.
Exactly $(n-1)^k 128^k$ tuples return a Boolean. This includes both
`some true` and `some false` and excludes `none` from a failed draw.
At most one in $n-1$ of those tuples returns `some true`. For $k=0$
the empty tuple is the only choice and the invalid signature fails.

[`wire_bound`](../../../lean/WireCount.lean) starts from the wire list
alone and a failed individual check. If a row fails to parse, every
draw sequence gives `some false`. Otherwise the proof splits each
signature into two 66-byte fields and constructs the ordered rows
required by `draft_bound`. For traces returning a Boolean with at most
one failing item, `trace_single` proves that the batch accepts exactly
when every signature passes. Reader errors have a separate result.

The [draft cases](../../../lean/BatchCases.lean) distinguish a malformed
equation anywhere in the list from a sampling error. For nonempty
parsed inputs, `draw_failure` characterizes the latter by a short list
or a rejected coefficient among the required draws. The draft models
a list of bytestrings. Go also distinguishes nil readers and specific
read errors. `singleton` shows that the draft agrees with ordinary
verification for one fixed-width item regardless of the draw list.

### When batch verification reads randomness

The [public proofs](../../../lean-goose/PublicBatch.lean) separate
three cases. An empty batch returns false. A singleton calls the
individual verifier. Neither requires a reader. For larger batches,
a malformed row returns false before any draw. A missing reader
produces an error only after all rows pass preparation.

The first coefficient is one. For each later row, Go requests 66
bytes through `io.ReadFull`, masks the high seven bits and rejects
zero or an out-of-range scalar. A failed read propagates its error.
The postcondition relates the reader state to the original unmasked
bytes. Once all draws succeed, the result satisfies `BatchResult`.

The theorem requires separate ownership of each item’s message
and each present key and signature. Shared buffers and repeated
pointers need a further ownership argument. It inherits the weighted
check’s size bound and assumes Perennial’s reader contract, expansion,
array equality and slice conversion. The reader contract specifies
I/O behavior. Independence and uniformity remain caller obligations.

### How Go aggregates an ordered roster

[`wp_group`](../../../lean-goose/Group.lean) follows `Profile.Group`
for 67-byte keys. Go rejects fewer than two entries and compares
each key with all earlier entries before hashing the concatenation.
The second signer gets coefficient one. Each other coefficient
comes from the list digest and that signer’s full compressed key.
Invalid points, zero coefficients and an aggregate at infinity fail.

For a finite aggregate the last loop adjusts every coefficient
according to the low bit of the affine y coordinate. The theorem
returns the aggregate x coordinate, list digest, signed weights
and copies of the roster and message. The caller retains the inputs.
It assumes array equality, slice conversion and expansion at 64 and
98 bytes. It starts with the supplied order.

### How Go constructs a signer context

[`wp_newContext`](../../../lean-goose/NewContext.lean) applies
options satisfying the `WithKnownSigners` contract. The last roster
wins. Go rejects invalid local keys and missing signer pointers
before sorting the copied encodings. Without sorting, the input order
is preserved. With sorting, the result is a permutation ordered by
all 67 unsigned bytes. The proof uses Perennial’s `slices.SortFunc`
theorem and its lexicographic model of the assembly-backed
`bytes.Compare`. It does not verify the assembly.

The [index proof](../../../lean-goose/Search.lean) locates the
local signer in this order. A missing local key or a failed group
calculation returns an error. The proof assumes separate ownership
of the supplied signer objects, at most $2^{62}$ entries, the group
premises and the 67-byte conversion. An aliased signer list requires
a separate argument.

### Which keys a context returns

The [context proofs](../../../lean-goose/ContextKeys.lean) separate
a missing roster from an invalid aggregate key. `CombinedKey` checks
the roster length before lifting the cached x coordinate. `PubKey`
dereferences the local result, so its proof requires a valid secret
and a finite fixed-base product. `SigningKeys` returns the entries in
registration order. Each valid entry owns a separate public key.
A malformed entry yields a nil pointer because Go discards that
parser error. The input roster stays unchanged.

### What happens on a partial signature I/O error

The [encoding proof](../../../lean-goose/PartialIO.lean) gives the
caller's writer the 66 response bytes once. The local `WriteOnce`
contract requires the same bytes back and lets the caller specify
what the count and error mean for its own state. A writer error
passes through even if the count differs from 66. With a nil error,
any count other than 66 returns the value of `io.ErrShortWrite`.

The decoder uses the pinned proof of `io.ReadFull`. It assumes a
reader satisfying `io.readerOk` for each remaining buffer length,
the initialized I/O globals and field equality for the range check.
A read error passes through unchanged. After a complete read, a
value at or above the group order returns `noncanonical response`.
Only a complete, canonical response replaces the old share. These
are partial correctness results. They do not guarantee progress
for a reader that keeps returning zero bytes and a nil error.

### How Go builds the signing round

[`wp_session`](../../../lean-goose/SigningRound.lean) follows the
two sums in `SigningGroup.session`. The nonce count must match the
key count. After $j$ iterations each accumulator represents one
column of the first $j$ nonce pairs. If either point fails to parse,
the entire list fails, regardless of the remaining entries.

Call the two sums $A$ and $C$. Both must be finite. Go hashes their
compressed encodings, the aggregate key and the message under
`musig/binding` to obtain $b$. It then rejects an infinite $A+bC$.
For a finite point the theorem relates the returned round to $b$,
the affine x coordinate, the low bit of the affine y coordinate
and the Schnorr challenge. It preserves the nonce and message bytes.

The proof requires two 67-byte arrays per nonce, the expansion
contract, field equality and slice conversion at 66 and 98 bytes.
It models the projective formulas. It does not establish that a
particular calling session has collected the right nonce roster.

### How Go checks one partial signature

[`wp_checkPartial`](../../../lean-goose/CheckPartial.lean) follows
`SigningGroup.checkPartial` for a signer whose index selects both a
key and a weight. Go parses the key and both public nonce points
before testing the three success flags. If any parse fails, the
result is false. Otherwise, for nonce points $A$ and $C$, binding
coefficient $b$, challenge $e$ and signer weight $w$, Go compares

```math
zG = (-1)^{\mathrm{odd}}(A + bC) + (ew \bmod n)P.
```

The sign applies to both nonce points. The weight already accounts
for the aggregate key sign. The theorem requires canonical scalars,
a one-bit sign, the initialized table, field equality and 66-byte
slice conversion. It proves the two projective cross-product tests
on the formula model.

The [share proof](../../../lean/ShareCheck.lean) starts with three
triples representing the key and the two nonce points.
`share_check_correct` relates the cross products to group equality.
`share_accepted` then substitutes the response from the scalar formula
and proves acceptance for either parity. A zero response is allowed.
For the local signer, [`finish_trace`](../../../lean-goose/FinishWire.lean)
uses the compressed key and nonce output from construction. Signing
supplies the roster length and local pair. With a matching message
or a preprocessed pair, the callback either reports a round failure
or performs the [local check](../../../lean/FinishModel.lean).
[`finish_exact`](../../../lean/FinishExact.lean) proves that the
latter returns the exact response bytes. It uses the scalar bounds,
the binding coefficient bound and a parity bit. Decoding a generated
commitment recovers the original point, including its sign. This
argument makes no claim about the secrets of other participants.

[`start_trace`](../../../lean-goose/StartWire.lean) takes the matched
signer, 66-byte secret, 32 bytes of caller entropy and the result
of nonce generation. It records which hash domain and fields produced
the two scalars. [`start_exact`](../../../lean/DraftStart.lean) recovers
the same draft state in either message mode. A point at infinity
corresponds exactly to a zero nonce scalar. The result assumes the
matched key and roster and makes no entropy claim.

[`attempt_exact`](../../../lean/DraftAttempt.lean) follows a successful
draft `start` through signing. The message must respect any previous
binding, the signer must occupy its assigned slot, and preparation
and weight lookup must succeed. The proof recovers the local nonce
points from the serialized pair and shows that the computed response
passes `checkShare`. Given a callback trace with those same scalar
inputs, `attempt_finish` derives the same output bytes. `start_finish`
uses the same nonce scalars across both traces.

For a constructed roster and successful start, `attempt_success`
gives an equivalence. The message must match any prior binding, the
local pair must occupy its slot, and preparation must succeed.
`assembled_success` uses the completed roster to discharge the slot
check. Neither theorem assumes successful self-verification. Relating the
whole public session to those inputs is a separate obligation.

[`checked_share_points`](../../../lean-goose/ShareWire.lean) recovers
the signer key and both nonce parses from an accepted share. The
[shared model](../../../lean/ShareModel.lean) records the byte
subtraction in the compressed prefix, square root check and parity.
[`decoded_share`](../../../lean/ShareExact.lean) derives three
nonsingular points and their group equation for a canonical response
and binding scalar. A successful parse alone gives no evidence that
the sender knows the corresponding discrete logarithm.

[`checkShare_exact`](../../../lean/DraftShare.lean) compares the
draft's infinity test with the shared projective equation. It assumes
the decoded key, two represented nonces, matching slots and a binding
coefficient below $n$. A wrong response length or out-of-range scalar
fails before the group comparison. `checkShare_value` excludes any
other successful return. For a 66-byte aggregate key, `combine_exact`
characterizes success by the preparation result, all indexed share
checks and acceptance of the serialized sum. It retains the draft's
preparation and final verification conditions.

### How Go combines the shares

[`wp_combine`](../../../lean-goose/Combine.lean) starts with the
round proof. A successful round supplies two reduced scalars,
a parity bit and a 66-byte x coordinate. The share count must
match the key count. Before iteration $j$, every earlier share
has passed the scalar parser and the equation for its own signer,
and the accumulator holds their sum modulo $n$.

Once the loop finishes, Go serializes the x coordinate and the
sum. The proof follows the final call to `Verify` on these exact
bytes. A failure at any stage returns 132 zero bytes and false.

This theorem assumes one canonical weight per key, fixed-width
array values, the initialized generator table and the expansion,
array equality and slice conversion premises of its callees.
The [roster proof](../../../lean-goose/Group.lean) derives the signed weights.

[`combined_signature`](../../../lean-goose/ShareWire.lean) starts with
a successful `CombineResult`. It recovers the checked prefix for the
entire share list and shows that the actual output concatenates the
round nonce coordinate and the reduced response sum. These exact
halves satisfy `Triple.accepts` by the final verification in Go.

[`combine_accepted`](../../../lean/AggregateCheck.lean) takes a list
of shares that pass the projective checks, with their corresponding
points and a shared binding coefficient. It assumes the weighted key
sum is the even aggregate key and the combined nonce is finite.
The challenge hashes the two x coordinates and the message. The proof
sums both nonce columns separately, applies the nonce sign and reduces
the response after each addition. The resulting pair of 66-byte halves
satisfies `Triple.accepts` for either nonce parity. The theorem does
not establish that a particular Go session supplies those inputs.

[`round_accepted`](../../../lean/KeySum.lean) derives the aggregate
points from the individual triples. The sum of the unadjusted key
terms determines the sign of every weight. Negating each term negates
their sum, so the adjusted key has even $y$ and keeps the original
$x$. Both nonce columns are summed before applying the binding
coefficient. The proof checks the compressed encodings of those two
sums, uses them in the binding hash, and derives the challenge from
the final nonce, aggregate key and message.

The theorem assumes the raw coefficients are below $n$, the stored
weights have the prescribed sign, and the key and nonce sums pass
the infinity checks. Each share must pass its projective equation
with matching point representations.

[`checked_round`](../../../lean-goose/CheckedRound.lean) starts with
the aggregate and signed weights that `context_roster` retains from
`Group`. It requires matching list lengths, a successful round and
a checked prefix covering every share. The [round proof](../../../lean-goose/RoundWire.lean)
recovers the two sums in roster order and the exact binding and
challenge inputs. Each signer contributes one key, two nonce points
and one response to the [shared model](../../../lean/RoundModel.lean).

[`checked_round_accepted`](../../../lean/RoundExact.lean) derives
the point representations from those parses. Applying the aggregate
sign twice recovers each original coefficient. The proof uses the
share equations to establish `Triple.accepts` before Go performs the
final Schnorr check. The two builds check separate implications. The
remaining composition must connect these results to an entire public
session, including rejected submissions.

[`prepare_round`](../../../lean/DraftRound.lean) serializes the
two nonce points per signer and runs the draft parser on each pair.
The two column sums give the same binding input, combined nonce
parity and challenge as the projective round. `combine_round`
requires distinct re-encoded pairs and a roster with the matching
compressed keys and adjusted weights. It checks every response in
its slot and derives final acceptance from the share equations.

[`checked_combination`](../../../lean/DraftRoster.lean) starts one
step earlier. It requires at least two distinct re-encoded keys, the
nonzero coefficients given by the ordered key hash rule, and distinct
nonce pairs. The proof derives the aggregate key and adjusted weights
by replaying the draft's `roster` function, then applies `combine_round`.

[`ordered_round`](../../../lean-goose/OriginalRound.lean) follows the
three original Go slices by index. Given their widths and lengths,
a successful roster sum and every partial check, it derives the
[wire inputs](../../../lean/RoundInputs.lean) and the nonzero
coefficient at each position. The second signer gets one.
[`original_combination`](../../../lean/DraftInputs.lean) then uses
the checked round to prove that the draft returns the same signature
on those exact bytes. This step requires at least two signers,
distinct keys and distinct nonce pairs.

[`combined_inputs`](../../../lean-goose/Admission.lean) discharges
both distinctness checks. The group constructor retains the key
check in [`context_roster`](../../../lean-goose/ContextRoster.lean).
Each registered pair differs from the local pair and every earlier
peer. The fixed 67-byte boundary makes the concatenation of two
nonce encodings unambiguous. Given those session facts, the input
widths and a successful `CombineResult`, the proof records the exact
signature bytes in `combinedInputs`.
[`combined_result`](../../../lean/DraftInputs.lean) proves that the
draft returns those bytes. The two builds check the shared predicate
separately. These results cover successful rounds.

[`registered_session`](../../../lean/Registration.lean) starts from the
same successful session trace as `session_exact`. Remove the pair at
the local index and pass each remaining pair to the draft's `register`
in order. The successful signing attempt supplies the two point parses,
the exact count and the absence of duplicate pairs. Every registration
therefore succeeds and `assemble` recovers the original list. This
reconstructs a valid sequence of calls. The trace does not record
rejected submissions or their timing. For any individual submission,
`register_rejected` characterizes exactly when the draft returns `none`.

[`local_slot_result`](../../../lean/SessionRound.lean) takes the
ordered inputs and checked round, plus start and finish traces for
one signer. The nonce pair must occupy that signer's slot and the
message must respect the binding. The theorem derives the roster,
replays nonce aggregation and compares the local response with the
share used in the combined signature. Both pass the same equation.
Since the generator has order $n$, two canonical responses that pass
that equation have identical bytes. This argument assumes matching traces.

### What connects signing and combination?

[`session_trace`](../../../lean-goose/SessionWire.lean) starts with
the successful constructor, nonce, signing and combination results
for one signer and roster. It retains the list digest from the
constructor, looks up the weight at the original index and derives
both nonce scalars from the caller's bytes. The signing callback
computes a round before the group stores the message. Combination
computes it again. `round_agreement` shows that the same supplied
message, aggregate public key and ordered nonce pairs give the same
binding scalar, challenge and sign bit in both calculations.

The two builds check the [same statement](../../../lean/SessionModel.lean)
about the bytes. [`session_exact`](../../../lean/SessionExact.lean)
derives the roster, the published pair and the consumed state. It
identifies the local response in the share list and shows that the
draft combines those shares into the same verified signature.
The [public call proofs](../../../lean-goose/SessionCalls.lean)
carry these results through the heap. `open_session_source` recovers
the nonce inputs from a successful `NewSession`, including the 66-byte
secret and 32 bytes read from the caller. Registration can update the
nonce count and slots while the context and signer index stay fixed.

With the constructor facts and a full nonce roster, `wp_session_sign`
keeps the local response and the result of the signing callback.
`wp_session_submit` retains both while there is room for more shares.
On the last submission it derives the trace for the cached bytes or
returns the failed combination with the round full. `wp_session_final`
returns the same non-null pointer and preserves the trace for another
read. These rules require exclusive session access. Only
`wp_session_submit` requires a supplied share and space for it. The early rejection cases use separate rules below.
Expansion, array operations and package semantics retain their existing
assumptions.

What if the last nonce arrives after the first signing attempt?
[`wp_abort_incomplete`](../../../lean-goose/AbortedRound.lean)
keeps the public nonce slots, a nil callback, zero shares and an
empty cache. `abort_alias` transfers those facts between two handles
that point to the same round. `wp_abort_register` allows a late peer
to fill its slot. Even with a full roster, `wp_abort_retry` rejects
another signing attempt, `wp_abort_submit` rejects a non-nil share
and `wp_abort_final` returns nil. Each preserves the same facts.

The [session test](../../../protocols_test.go) also tries a second
message through a copy after a successful local signature. In that
case `wp_signed_retry` preserves the local share and transcript, so
the original handle can still collect the peer response. Both paths
require serialized access to the shared round.

The [public collection proof](../../../lean-goose/CombineSig.lean)
starts with a session under exclusive access. A nil share, a count of
zero or an already full round yields an error before any store. With
room for a peer, Go stores the response and increments the count.
An incomplete round returns false and no error. The last response
triggers `Combine` and, on success, the Schnorr signature parser.

A rejected last response leaves the count full. Only a successful
parse replaces the cached signature. The proof tracks these writes
and preserves the caller’s share. It needs a read share of the keys
and weights, full ownership of the nonce and response slices and the
132-byte conversion in addition to the internal verifier’s premises.
[`wp_collect_roster`](../../../lean-goose/CollectRoster.lean) uses the
read permissions from signing. It preserves the [share order](../../../lean-goose/ShareRoster.lean)
after each submission, including a rejected last response. In a full
round each nonlocal position has the same peer index in the nonce
and share lists. The ordering alone says nothing about who sent a
share. A complete trace starting at session construction remains open.

### Which signature can the session cache?

[`combine_canonical`](../../../lean-goose/CachedSignature.lean)
uses the final Schnorr check to bound the nonce coordinate by $p$
and the response by $n$. The parser reads the very same halves.
Consequently, the noncanonical signature branch in `CombineSig` is
unreachable after successful combination under the Go proof assumptions.

`terminal_collection` uses that fact when the count reaches the
roster length. Rejection returns the partial signature error and
preserves the cache. Success stores the new signature and returns
ownership of it. Given the aggregate data from `context_roster` and
the successful combination result, `wp_final_checked` proves that
`FinalSig` returns a non-nil pointer to those bytes. Its postcondition
includes the exact response sum, the verification predicate and the
checked round used in the separate curve proof.

### How the signing closure checks for reuse

The [early rejection proof](../../../lean-goose/Start.lean) follows
`SigningGroup.Start` up to the signer check. An invalid scalar, an
out-of-range index or a roster entry different from the compressed
public key gives the same result in either nonce mode. Go returns a
zero nonce pair, a nil callback and false. This proof assumes the
initialized generator table, a readable roster and Go equality for
scalar, field and compressed-key arrays.

For a matching signer, [`wp_start_nonces`](../../../lean-goose/NonceGen.lean)
follows both calls to `hashScalar`. The first five fields are the
fresh bytes, secret scalar bytes, signer key, roster digest and
aggregate key, in that order. Preprocessing uses `musig/pre/nonce1`
and `musig/pre/nonce2`. With a known message, Go appends a sixth
field even for the empty message and uses `musig/nonce1` and
`musig/nonce2`. The theorem returns ownership of the roster and
message bytes in either case.

The result relates each compressed point to fixed-base multiplication
of the corresponding model hash. If either point is at infinity,
Go returns the same empty result as for an invalid signer. Otherwise
it returns both points and a nonnil function. This step also assumes
the profile expansion contract and 98-byte slice conversion.

The `NonceCalls` postcondition gives the caller exclusive ownership
of the fresh flag. The first invocation takes the roster, the
original message, the supplied message, a canonical weight at the
signer slot and fixed-width nonce pairs. The proof follows the
returned Go function through the flag exchange before checking
the pair count or either commitment. An ordinary session compares
the two messages byte for byte. A preprocessed session copies the
supplied message into a new group.

Both paths run the session calculation, compute the response using
the same two secret nonce scalars and check the share before releasing
its 66 bytes. This uses the 66-byte conversion and nonce equality
premises as well. Every failure returns a zero share and false.
Every exit returns the set flag. `ReuseRejected` consumes that flag
and returns it set again, so the same rejection proof applies to
each subsequent call. The public signing proof uses the first
call and clears the callback pointer before invoking it.

The [atomic flag proofs](../../../lean-goose/NonceGuard.lean) cover
the `used.Swap(true)` operation in the closure. `wp_nonce_swap`
locates the transition at the underlying `SwapUint32` call. With
exclusive ownership, `wp_nonce_swap_owned` returns the previous flag
and leaves it set. Calling it again returns true.

For concurrent callers, `nonce_guard_init` places a permission in
an Iris invariant alongside the unused flag. `wp_claim_nonce` lets the
caller that observes false take that permission. It closes the invariant
with the flag set and the permission removed. A caller that observes
true receives no permission. The application must choose an exclusive
permission and connect the invariant to the flag allocated by `Start`.
The atomic operation alone does not prove the callback's response
equation or permit concurrent calls to the public session methods.

### Array copies in MuSig2

Goose checks for array assignments whose source and destination might
partially overlap. It rejected the direct writes to the roster in
`NewContext` and the peer slot in `CombineSig`. Each now reads the
source into a local array before writing the destination. This keeps
the overlap check enabled. The proofs for
[`NewContext`](../../../lean-goose/NewContext.lean) and
[`CombineSig`](../../../lean-goose/CombineSig.lean) follow those local
copies.

With Go 1.27.3 on an Apple M4 Max, `go tool objdump` showed an extra
stack copy at each site. We compared the [same benchmarks](../../../schnorr/musig2/copy_test.go)
on the original Go sources at `814fcb1` and with the two locals.
These are medians of eight 300 ms runs with one logical processor,
alternating which binary ran first.

| Three-signer operation | Direct assignment | Local array | Allocations in either version |
| --- | ---: | ---: | ---: |
| Create and sort the roster, then aggregate keys | 2.51 ms | 2.54 ms | 31 |
| Register the first peer response | 2.55 ns | 3.80 ns | 0 |

The context timings overlap. The intermediate response costs about
1.25 ns more. This measurement excludes the last response, which
triggers group verification. Run the benchmarks with

```sh
go test ./schnorr/musig2 -run '^$' -bench . -benchmem -cpu 1 -count 8 -benchtime 300ms
```

### Coverage in draft 6

In draft 6, [the scalar proof](../../../lean-goose/Wide.lean) reads
66 bytes, keeps 521 bits and subtracts the order when needed.
[HashScalar](../../../lean-goose/HashScalar.lean) uses this rule for
nonces, key weights and nonce bindings. [Split](../../../lean-goose/Split.lean)
applies it to the first 66 bytes of a 130-byte HD stream and preserves
the last 64. The challenge uses its own 32-byte request.

The [current inventory](coverage.md) covers 158 named Go functions and
methods across five packages. Only the two ECDH functions lack body proofs. These include [five internal adaptor
operations](coverage.md#adaptorgo) and [seven public wrappers](coverage.md#presignaturego).
The [MuSig2 reservation and tweak entries](coverage.md#musig2-reservations-and-additive-tweaks)
cover reservation, competing claims and option handling. Connecting
them to the public session and context constructors remains open.
The inventory links each contract to its assumptions. For example,
the Go signing proof assumes a contract for SHAKE256. The [security
proof](vcvio.md#packed-points) models an ideal source of bytes.

## Replay

Use a checkout containing the [draft 1 revision](../../../lean-goose/README.md#replay-the-proofs)
for the historical examples. Use Go 1.24 or later for the library. We ran the full replay with Go
1.27.3 and Lean 4.34.1. From the project root, with elan installed, run

```sh
./lean/check.sh
(cd lean && lake build Proofs)
go test -race -tags stdlib ./...
git clone https://github.com/mit-pdos/perennial.git ../perennial-p521
git -C ../perennial-p521 checkout --detach 4b18a8f4bb14e57a2eec31007f881afa45711f2e
./lean-goose/check.sh ../perennial-p521
(cd lean-vcv && lake build Security)
```

The [script](../../../lean-goose/check.sh) compares regenerated files
byte for byte and checks the [axiom list](../../../lean-goose/Audit.lean).
Some generated Perennial dependencies emit warnings about unfinished
proofs. The audit rejects any theorem on its list that depends on
`sorryAx` or any axiom outside `propext`, `Classical.choice` and
`Quot.sound`. The translator, Go semantics and package assumptions
remain part of the trust boundary.
