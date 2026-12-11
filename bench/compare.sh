#!/bin/sh
# Alternate the two binaries so each implementation sees the same host load
# over the run. We time only operations with a matching affine interface.
set -eu
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

# Select one toolchain even if the caller has an older default Go version.
GOTOOLCHAIN=$(cd bench && go env GOVERSION)
export GOTOOLCHAIN

go test -tags stdlib -c -o "$out/local" ./internal/curve
(cd bench && go test -c -o "$out/reference" .)

go version
for round in 1 2 3 4 5; do
    for binary in local reference; do
        "$out/$binary" -test.run '^$' -test.bench '^Benchmark(P521|Affine|Secp256k1)$/^(Add|Double|ScalarBaseMult|ScalarMult)$' \
            -test.benchmem -test.benchtime 300ms
    done
done
