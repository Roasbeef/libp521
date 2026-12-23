# Does Waystone's C verifier check the same signature?

Suppose we hand both verifiers a public key, a message and a signature.
The C caller has to parse the public key first. Lean starts with the
three byte strings. How do we compare the two when one verifier might
reject the input before the other even computes a challenge?

We wrote [one acceptance rule in Lean](../lean/WaystoneDecision.lean).
We [supply every argument](../lean/WaystoneConcrete.lean) before we
export it, down to the bit operations in SHA256 and the signed
arithmetic in the affine formulas. We prove both directions. For
example, if a key has an invalid header, neither verifier can accept
a signature under that key.

| Given the same three lists of unsigned bytes | Checked result |
| --- | --- |
| [Lean, `verify_concrete`](../lean/WaystoneConcrete.lean) | The executable verifier returns true iff the rule holds. |
| [Rocq, `parsed_concrete_iff`](ConcreteBytes.v) | Parsing the public key, then verifying, returns true iff the rule holds. |
| VST, [`body_wire_parse`](CVerifier.v) and [`body_concrete_verify`](ConcreteVerifier.v) | If a call satisfies its preconditions and returns, its status and memory satisfy the postcondition. |

The shared domain has a 66-byte public key and a 131-byte signature.
The C caller also needs a valid context, readable input buffers,
writable space for the parsed key and a message shorter than $2^{60}$
bytes. A failed parse ends the call sequence. We prove the two
function bodies separately. VST checks memory safety under the
contracts and leaves termination open. We rely on the
[translation of the predicate](#what-crosses-the-boundary) between
the two kernels.

## Start with the first byte

Consider a finite point with odd y and bit 520 of x set. Its first
byte is `0x0b`. If bit 520 of the signature response is set too,
the signature starts with `0x1f`. What goes into the challenge?

| Object | First byte | Remaining bytes |
| --- | --- | --- |
| Point | `000010YX` | Low 520 bits of x |
| Scalar with a type header | `00010S00` | Low 520 bits of s |
| Signature | `00011SYX` | Low 520 bits of x, then low 520 bits of s |

Here `X` and `S` are the high bits of x and s, and `Y` is the parity
of y. The challenge uses the 66-byte **point** starting with `0x0b`.
Hashing the first 66 bytes of the signature would include the response
bit and the scalar type.

[Encoding.v](Encoding.v) proves the big-endian recurrence for every
width. [Codec.v](Codec.v) relates the headers and tails to Waystone's
Rocq encoders. [WaystoneRefinement.lean](../lean/WaystoneRefinement.lean)
proves the corresponding equalities for the executable Lean code.
[WireConstants.v](WireConstants.v) checks the field prime, curve
coefficient, group order, generator coordinates and challenge tag.

## What does the parser accept?

For a 66-byte input, the [parser theorem](Parse.v) requires a pair
of integers in the interval $[0,p)$ satisfying

```math
y^2+3x \equiv x^3+b \pmod p.
```

The point must encode back to the exact input. Moving the subtraction
to the left lets Lean use natural numbers without truncating a negative
intermediate. Both `parse_iff` proofs go in both directions. They
cover invalid headers and coordinates as well as valid keys.

## What does the verifier accept?

Write $C$ for the point encoder, $S$ for the signature encoder and
$t$ for SHA256 of the ASCII string `secp521r1-schnorr/challenge`.
We compute the challenge by reading the digest as a big-endian integer.

```math
e=\mathrm{int}_{\mathrm{be}}\left(
  \mathrm{SHA256}(t\parallel t\parallel C(R)\parallel C(Q)\parallel m)
\right).
```

For finite points $Q$ and $R$, the acceptance rule requires all of

```math
C(Q)=pk,\quad S(R,s)=sig,\quad 0\le s<n,\quad sG=R+eQ.
```

[VerifyCanonical.v](VerifyCanonical.v) starts from Waystone's
decoder theorems. [Equivalence.v](Equivalence.v) proves the result
for any digest. That's useful for reasoning about the transcript.
It still leaves a question. Do both verifiers compute the same
challenge on those bytes?

### Following the challenge through SHA256

Take the 66-byte encoding of $R$ from the example above. Append
the key and an empty message. The outer hash sees 196 bytes, since
the two tag digests add 64 bytes. Padding brings this to four
64-byte blocks. For a longer message, we have to cover every extra
block and the case where padding itself spills into another block.

* [WaystoneHash.lean](../lean/WaystoneHash.lean) specifies the
  padding, word schedule, 64 rounds per block and output bytes.
  [WaystoneHashProof.lean](../lean/WaystoneHashProof.lean) connects
  those operations to the executable Lean digest. [WaystoneListHash.lean](../lean/WaystoneListHash.lean)
  gives us the same digest on lists of unsigned bytes.
* [HashBridge.v](HashBridge.v) connects the imported hash to
  Waystone's Rocq SHA256 for every list of bytes. [NatDigest.v](NatDigest.v)
  proves that converting each natural number to an integer commutes
  with the whole computation. For example, Lean's natural subtraction
  stops at zero. [NatHash.v](NatHash.v) checks every use of this
  operation, including the indices into the message schedule.
* [HashExamples.v](HashExamples.v) also checks one, two and eleven
  blocks against the upstream SHA256 examples.

### Comparing the points

The two developments store points differently. Lean uses points
over a finite field. In Rocq, two integers can denote the same field
element. We compare the point at infinity separately and reduce each
finite coordinate to its representative in $[0,p)$.

[WaystoneGroup.lean](../lean/WaystoneGroup.lean) spells out addition,
including doubling, opposite points and the identity. We specify
scalar multiplication by repeated addition. Both implementations
can use faster algorithms. [Lean](../lean/WaystoneIntegralGroup.lean)
and [Rocq](AffineGroup.v) prove that converting the result of
addition or scalar multiplication gives the same point as applying
the shared formulas to the converted inputs.

[Decision.v](Decision.v) puts the digest and group equation back
together. [NatDecision.v](NatDecision.v) then proves the result on
the same input representation as Lean. The reverse direction uses
the lower bounds on all four coordinates and the response. Without
those bounds, converting a negative integer to a natural would
silently turn it into zero.

### What happens when parsing fails?

[`concrete_parse_failed`](ConcreteVerifier.v) rules out an accepting
witness if parsing failed. On success, `concrete_verify_spec` uses
the [same C contract](CVerifier.v) as `wire_verify_spec`. It carries the
original public-key bytes along with the parsed object. This lets
us state the result in terms of what the caller supplied, even
though the C verifier only receives the object. Both body proofs
use the upstream contracts for the functions they call.

## Where does VCVio enter?

[WaystoneVerifier.lean](../lean-vcv/WaystoneVerifier.lean) proves
`concrete_iff_typed`. A successful deterministic check identifies the
typed public key, nonce and response and the exact oracle query that
the game would make. The game can get a different answer from the
concrete digest. [The game equality](../docs/wiki/verification/tweaked-schnorr.md#does-this-change-the-bound)
compares two programs using the same oracle.

This proof covers the final check. Signing has its own transcript and
failure behavior. The result also leaves timing, compiled machine
code, and a proof of the Go implementation of this profile open.

## How do we check the operations themselves?

Suppose the SHA256 code asks for word 16 of a list that only has
16 entries. Indexing starts at zero. What value does it get?

Lean's `a[i]?.getD 0` gives zero. Rocq's `nth i a 0` does too.
Reading the two call sites used to be how we checked this part.
[`lookup_val`](LeanLists.v) now proves agreement for every list
and index. [`lean_get_eq`](LeanDigest.v) applies that proof to the
function used in the digest. Changing either default to one makes
the proof fail. This example checks the operation on its whole
domain. It doesn't imply that a real hash reads beyond its schedule.

We still import the [generic algorithm](Imported.v) so we can
reason about individual operations in Rocq. A [second export](Concrete.v)
gives us the predicate with **all** of Lean's arguments supplied.
Here's how we connect the two.

* [Natural arithmetic](LeanNat.v), [division](LeanDivision.v) and
  [bit operations](LeanBitwise.v) relate the imported Lean functions
  to Rocq's arithmetic. [Signed integers](LeanIntegers.v) cover
  negative slopes and the remainder convention for field division.
* [Byte conversion](LeanWire.v) and the [codec](LeanCodec.v) relate
  the two representations of the same input. [`lean_digest_arg`](LeanDigest.v)
  checks that we proved equality for the digest actually passed to the
  imported rule. [`pt_scale`](LeanGroup.v) does the arithmetic for an
  arbitrary scalar and point, including the point at infinity.
* [`imported_is_claims`](LeanDecision.v) identifies the whole imported
  predicate. [`claim_equiv`](LeanDecision.v) keeps the same five numbers
  on each side, the coordinates of $Q$ and $R$ and the response $s$.
  Lean propositions arrive in Rocq's proof-irrelevant `SProp`. We can
  construct witnesses there. In the other direction we split on the
  verifier's Boolean result. If it returned false, the same witnesses
  would contradict the [natural-number theorem](NatDecision.v). That
  gives us [both directions](ConcreteBytes.v) without assuming we
  can extract data from an erased proof.

### Why did UInt32.toBitVec matter?

The pinned importer models the field of `UInt32` as `Fin (2^32)`.
Lean 4.34.1 projects a `BitVec 32`, which wraps that finite integer.
The types differ. Rocq rejects the projection before evaluating any
hash rounds. How did we get here when the rule uses natural numbers?

Generic powers pull in Lean syntax through their typeclass instances.
List indexing can pull in code for reporting errors. Both paths
reach strings, characters and ultimately `UInt32`. The [portable
definition](../lean/WaystoneConcrete.lean) uses explicit powers and
the head of the list after dropping the preceding entries. It also
defines bit operations by structural recursion to avoid importing
Lean's general well-founded recursion machinery. Lean checks
`bits_eq` on every input, then proves `concrete_eq` for the whole
predicate. The executable verifier stays the same.

## What crosses the boundary?

We followed [lf-lean's export and import approach](https://github.com/theorem-labs/lf-lean#how-verification-works).
Lean checks `verify_concrete`. We export the **predicate** it refers to.
Rocq imports that predicate and checks `parsed_concrete_iff`. Neither
kernel checks the other kernel's complete proof.

We still trust the exporter and importer to preserve the term,
including the importer's predeclared natural numbers, ordering,
equality and conjunction. We also rely on the C source corresponding
to the Clight input. The original `parsed_natural_iff` remains closed
under the Rocq global context. The new `parsed_concrete_iff` reports
definitional uniqueness of identity proofs (UIP) for `Lean.eq`,
`Lean.eq_inst1`, `Concrete.True` and `Concrete.HEq_inst1`. This kernel
setting lets Rocq identify proofs of the same equality by conversion.
No axiom asserts agreement between the two verifiers.

The VST body proofs also inherit classical reasoning, extensionality
and the standard library's classical real-number decision principles.
The replay prints the assumptions. The Lean [axiom check](../lean-vcv/Security.lean)
permits only propositional extensionality, choice and quotient soundness.

## Replay

Use a fresh, disposable checkout of
[Waystone libsecp at 64234f80](https://github.com/BitcoinWaystone/libsecp/tree/64234f80e1e49755876aa1db283bcd7b63a7cdce/verif).
The external build writes into its `verif` directory. The library and
its fixtures stay outside this repository.

The replay used OCaml 5.2.1 in a separate opam switch with the Rocq
released repository enabled. The exact packages were Rocq 9.2.1,
stdlib 9.2.0, [rocq-lean-import 0.0.2](https://github.com/rocq-community/rocq-lean-import/tree/v0.0.2),
coq-coqprime 1.9.1, coq-compcert 3.18 and VST 2.17. Use the text
format from [lean4export at c9f8373](https://github.com/leanprover/lean4export/tree/c9f8373f8a37a65c0ed9bfd20480a3d7481a163e).
Build it with the same toolchain as this checkout's Lean model.

```sh
# Start in the libp521 root. Set these to absolute paths.
secp=/path/to/libsecp
exporter=/path/to/lean4export
toolchain=$(cat lean/lean-toolchain)
(cd "$exporter" && ELAN_TOOLCHAIN="$toolchain" lake build lean4export)
opam exec --switch=waystone-rocq -- ./lean-rocq/check.sh \
    "$secp" "$exporter/.lake/build/bin/lean4export"
(cd lean-vcv && lake build Security)
```

[check.sh](check.sh) compares the C source with Clight before the
build. The pinned Clight targets x86-64. On Apple silicon, regenerate
the three programs **in a second disposable copy** before running
the same check there. Keep the original checkout for comparison.

```sh
arm=/path/to/second-disposable-copy
opam exec --switch=waystone-rocq -- sh "$arm/verif/check.sh" --update
opam exec --switch=waystone-rocq -- ./lean-rocq/check.sh \
    "$arm" "$exporter/.lake/build/bin/lean4export"
```

The last step of the script runs `rocqchk` recursively, including
the upstream primality certificates. Allow time for that step.
The constants in the Lean source use 60-bit pieces because the
importer saves large literals in its parser state. Rocq 9.2.1's
standalone checker cannot read that representation. Both kernels
check the reassembled values against their own P-521 constants.
