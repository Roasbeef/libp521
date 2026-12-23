# Checking several Schnorr signatures

Pass a slice of [BatchItem](../../../schnorr/batch.go) values and a
fresh cryptographic random source or nil. A final MuSig2 signature works here
with its aggregate key. A partial signature has a different equation.

```go
items := []schnorr.BatchItem{
    {PubKey: alice, Message: first, Signature: sigA},
    {PubKey: group, Message: second, Signature: sigB},
}
ok, err := schnorr.BatchVerify(items, rand.Reader)
```

Here the caller imports `crypto/rand`. The library accepts an
`io.Reader` and keeps its dependency graph free of `math/big`.
An error means verification could not finish. A false result without
an error rejects the batch. To find which entries failed, call
`item.Signature.Verify(item.Message, item.PubKey)` on each one.

An empty batch fails. A singleton uses individual verification.
A nil message denotes the empty byte string. Missing keys or signatures
fail before sampling. In larger batches the first coefficient is one.

* With a reader, supply 66 fresh bytes per additional item. An invalid
  draw or short read returns an error. Never let a peer supply that stream.
* With nil, the verifier hashes all typed keys in order, then all messages,
  then all compact signatures. SHAKE256 expands that SHA256 digest into
  successive big-endian 128-bit coefficients. Zero is permitted. This
  generator choice is local to this implementation. The same ordered
  batch gives the same coefficients each time.

The proofs below for independent nonzero draws concern the reader path.
A deterministic batch needs a separate soundness argument.

## Why the weights matter

Take two copies of a valid signature and change the responses to $s + 1$
and $s - 1$ modulo n. Each fails alone. With both weights set to one,
the two changes cancel. With weights one and two, the residual is −G.
Run `go test ./schnorr -run TestBatchCancellation` to see both cases.
The [packed draft](../specs/packed.md#schnorr-and-batch-verification) preserves
the [original sampling rule](../specs/schnorr.md#randomized-batch-verification).

Each reader draw has 528 bits. Go discards the top seven, so the 128
encodings of weight one all produce the same cancellation. The test
checks each encoding. Setting the next bit changes the weight to
$2^{520}+1$ and the batch fails. The [mask proof](../../../lean/BatchMask.lean)
counts the encodings for every legal weight.

## How the verifier shares work

The verifier fixes each challenge and lifts both points before the
first read. It combines the responses into one generator multiplication.
For the other side, [the curve package](../../../internal/curve/batch.go)
groups points by four-bit scalar digits. A running sum from bucket 15
down to 1 counts each point as many times as its digit. All points share
the four doublings between windows. Bucket access depends on the digits.
Use this variable-time code only for public verification.

[Buckets.lean](../../../lean/Buckets.lean) proves the running sum
invariant. With i buckets left, the points already in the running sum
contribute i more times. The proof then splits each scalar into its
low digit and the quotient by 16. Applying this step 131 times covers
all 521 bits. The theorem `batch_rhs` equates that computation with the
right side of the weighted check for canonical weights. Connecting
the Go array accesses and limb shifts to this model remains open.

[The single-failure proof](../../../lean/BatchSingle.lean) covers
every position, including the first one with its fixed coefficient.
[`TestBatchSingleFailure`](../../../schnorr/batch_test.go) changes
one response among four copies of a valid signature and checks that
verification consumes all three draws before rejecting. With two
bad signatures, the cancellation test in the same file shows why
the reader must still supply fresh randomness.

Run `go test ./schnorr -run '^$' -bench Batch -benchmem -count 5`.
Each pair checks the same signatures. The weighted case reads from
memory, so it excludes the cost of generating random bytes. An initial
[short run](../../raw/batch-m4-max.txt) on an M4 Max took 3.12 ms
for two signatures versus 1.94 ms individually. With 32 signatures the
times were 18.12 ms and 30.82 ms. Measure your own workload before
choosing a batch size.
