#!/bin/sh
# Replay the translation and check the arithmetic and Go theorems together.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
perennial=$(CDPATH='' cd -- "${1:?supply the pinned Perennial checkout}" && pwd)
rev=4b18a8f4bb14e57a2eec31007f881afa45711f2e
(cd "$root/internal/curve" && go run gen.go -check)
cd "$perennial"
if [ "$(git rev-parse HEAD)" != "$rev" ] || ! git diff --quiet HEAD -- .; then
    echo "Expected Perennial at $rev with unchanged tracked files." >&2
    exit 1
fi
cmp lean-toolchain "$root/lean/lean-toolchain"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
go build -o "$out/" ./goose/cmd/goose ./goose/cmd/proofgen
lake build Perennial.Proof.math.bits.Mul64 Perennial.Proof.encoding.binary.Base Perennial.Proof.errors.Base
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
base=github_com/roasbeef/libp521
pkg=$base/internal/curve
hd=$base/bip32
translate() {
    "$out/$1" -out "$out/$2" -configdir "$root/lean-goose/Code" \
        -dir "$root" -lean-root github.com/roasbeef/libp521= ./internal/curve ./bip32
    cmp "$root/lean-goose/$2/$pkg.lean" "$out/$2/$pkg.lean"
    cmp "$root/lean-goose/$2/$hd.lean" "$out/$2/$hd.lean"
}
translate goose Code
translate proofgen GeneratedProof
for name in Field Shake Spec; do
    lean -DwarningAsError=true --root="$root/lean" -o "$out/$name.olean" "$root/lean/$name.lean"
done
for name in "Code/$pkg" "GeneratedProof/$pkg" "Code/$hd" "GeneratedProof/$hd" \
        Correction Mac Parameters ScalarBit SignedDigit ChainCode Audit; do
    lean -DwarningAsError=true --root="$root/lean-goose" \
        -o "$out/$name.olean" "$root/lean-goose/$name.lean"
done
echo "Verified the snapshots, models, Go proofs and axiom audit."
