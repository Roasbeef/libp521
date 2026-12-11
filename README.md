# libp521

We're building a fixed-limb Go implementation of
[secp521r1](docs/wiki/curves/secp521r1.md) with Lean 4 proofs. The
package has internal implementations of [Schnorr](docs/wiki/specs/schnorr.md),
[HD derivation](docs/wiki/specs/hd.md) and [MuSig2](docs/wiki/specs/musig2.md).
The Go library has no external dependencies and doesn't use `math/big`.

**Experimental. Don't use real keys.** The protocol drafts have their
own transcripts and encodings. They aren't compatible with Bitcoin's
existing keys or signatures. The package has no exported API. Timing
behavior and end-to-end correctness remain unverified.

Start with the [wiki](docs/wiki/overview.md). Follow a
[field product](docs/wiki/implementation/field.md) into
[projective addition](docs/wiki/implementation/points.md), or compare
[the affine benchmarks](docs/wiki/implementation/benchmarks.md) with
Go's standard library.

## Replay

```sh
go test ./...
go vet ./...
go test -race -tags stdlib ./...
./lean/check.sh
(cd lean && lake build Proofs)
```

The optional `stdlib` tag compares the group operations with Go's
`elliptic.P521()`. The [vector checks](docs/wiki/specs/vectors.md)
use a separate Lean implementation. See [verification](docs/wiki/verification/overview.md)
for mathlib setup, the pinned Goose replay and the precise proof boundary.
