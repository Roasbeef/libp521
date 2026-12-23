# Does Waystone's C verifier check the same signature?

Suppose we hand both verifiers a public key, a message and a signature.
The C caller has to parse the public key first. Lean starts with the
three byte strings. How do we compare the two when one verifier might
reject the input before the other even computes a challenge?

We wrote [one acceptance rule in Lean](../lean/WaystoneWire.lean)
and imported it into Rocq. Each kernel checks a proof about the
verifier in its own development. The C proofs cover the Clight
functions for parsing and verification under their VST contracts.
The two interpretations still supply their own SHA256 and group
operations. Proving those interpretations agree is the remaining
step before we can claim identical decisions across implementations.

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

[VerifyCanonical.v](VerifyCanonical.v) starts from Waystone's decoder
theorems. [Equivalence.v](Equivalence.v) proves the result for an
arbitrary digest, then specializes it to SHA256. `parsed_iff_imported`
also covers a caller that rejects a failed parse and verifies only
when it gets a public-key object.

[CVerifier.v](CVerifier.v) gives the two C function bodies contracts
stated in terms of the imported rule. `body_wire_parse` preserves the
object returned by a successful parse. `body_wire_verify` remembers
the original bytes of that object as a proof parameter. For a valid
call the return value is 1 iff the imported rule accepts. The caller
must provide valid memory, an initialized context, a 66-byte key,
a 131-byte signature and a message shorter than $2^{60}$ bytes.
The proof reuses the upstream contracts for the functions they call.

## Where does VCVio enter?

[WaystoneVerifier.lean](../lean-vcv/WaystoneVerifier.lean) proves
`accepts_iff_typed`. A successful deterministic check identifies the
typed public key, nonce and response and the exact oracle query that
the game would make. The game can get a different answer from the
concrete digest. [The game equality](../docs/wiki/verification/tweaked-schnorr.md#does-this-change-the-bound)
compares two programs using the same oracle.

This proof covers the final check. Signing has its own transcript and
failure behavior. The result also leaves timing, compiled machine
code, and a proof of the Go implementation of this profile open.

## What crosses the boundary?

We followed [lf-lean's export and import approach](https://github.com/theorem-labs/lf-lean#how-verification-works).
[Imported.v](Imported.v) reads a fresh export of the small definitions.
The exporter and importer must preserve their meaning. We keep mathlib,
VCVio and VST in their respective proof assistants. The remaining
correspondence needs to preserve byte containers and arithmetic,
identify points up to field congruence, commute with addition and
scalar multiplication, and give equal SHA256 digests for equal inputs.

Rocq reports the functional results closed under the global context.
The VST body proofs inherit classical reasoning, extensionality and
the standard library's classical real-number decision principles.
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
