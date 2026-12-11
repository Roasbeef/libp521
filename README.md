# libp521

We're building a fixed-limb Go library for [secp521r1](docs/wiki/curves/secp521r1.md)
with Lean 4 proofs. The goal is to support Bitcoin-style Schnorr signatures,
HD key derivation and MuSig2 over P-521 without using `math/big`.

Experimental. Don't use this project with real keys. The
[protocol designs](docs/wiki/concepts/protocols.md) are preliminary and
incompatible with existing Bitcoin keys and signatures.

Start with the [wiki](docs/wiki/overview.md) or follow a
[field product](docs/wiki/implementation/field.md) from its limbs to the
[proof obligations](docs/wiki/verification/overview.md).

## Running the checks

Run `go test ./...` and `go vet ./...` from this directory. For the
arithmetic proofs alone, run `(cd lean && lean -DwarningAsError=true Field.lean)`.
The [replay instructions](docs/wiki/verification/overview.md) cover Goose.

The current package is internal in scope. It has no exported API. We have
a Go proof for the correction step and Lean models for field arithmetic.
Proving the other translated Go functions remains open.

See the [M4 Max benchmarks](docs/wiki/implementation/benchmarks.md) for
the field timings and Go's `elliptic.P521()` baseline.
