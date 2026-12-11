# Replaying the SHAKE256 examples

Run `./lean/check.sh` from the root. It checks the Lean files, runs
[Vectors.lean](../../../lean/Vectors.lean) and compares stdout with
[the checked-in examples](../../../testdata/shake256.txt). Then run
`go test -run TestLeanVectors .` to compare the Go outputs at each step.
Each line contains a label, one space and lowercase hex.

| Draft | Inputs | Outputs |
|---|---|---|
| [HD](hd.md) | Seed bytes 00 through 3f, then indices 0x80000007 and 42 | Each private node as S(d) followed by its chain code, then the last compressed public key |
| [Schnorr](schnorr.md) | Secret 3, auxiliary integer 4 in 32 bytes, ASCII message `libp521` | X-only public key and signature |
| [MuSig2](musig2.md) | Secrets 3 and 5 in order, 32-byte test integers 6 and 7 as freshness inputs, same message | Aggregate x, both public nonce pairs, both shares and the signature |

These small integers are reproducible test inputs only. Never use them
as actual secrets or freshness inputs.

The [executable spec](../../../lean/Spec.lean) evaluates successful
examples. It uses Jacobian mixed addition and natural-number arithmetic.
For MuSig2 the oracle knows both secrets, so it can sum scalars before
multiplying by G. The Go implementation adds the public points. Agreement
checks these examples across different algorithms. It leaves the
universal group law, rejection behavior and fault handling to separate
proofs and tests.
