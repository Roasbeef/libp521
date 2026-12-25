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
lake build Perennial.Golang.Theory.IfJoin Perennial.Proof.math.bits.Mul64 Perennial.Proof.math.bits.Link Perennial.Proof.encoding.binary.Results Perennial.Proof.errors.Base Perennial.Proof.io.Link \
    Perennial.Proof.sync.atomic.Link Perennial.Proof.bytes.initialize Perennial.Proof.bytes.Compare Perennial.Proof.slices.Link
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
base=github_com/roasbeef/libp521
packages="$base/internal/curve $base $base/bip32 $base/schnorr $base/schnorr/musig2"
# Only the Go interface is needed for the external hash. There are no
# local proofs of SHA-3 streaming types or the standard library body.
"$out/goose" -out "$out/Code" -configdir "$root/lean-goose/Code" \
    -dir "$root" -lean-root crypto/sha3= crypto/sha3
cmp "$root/lean-goose/Code/crypto/sha3.lean" "$out/Code/crypto/sha3.lean"
# Perennial already supplies the package and its initialization proof.
# Compare only the two additional function definitions from Goose so
# that importing these bodies cannot replace the pinned package model.
"$out/goose" -out "$out/extra" -configdir "$root/lean-goose/Code" \
    -dir "$root" -lean-root slices= slices
{
    cat <<'HEADER'
-- These two bodies extend the pinned slices package.
import Perennial.Code.slices

namespace Perennial.slices
noncomputable section
HEADER
    sed -n '/^\/-- Index returns/,/^noncomputable instance info/ {
        /^noncomputable instance info/!p
    }' "$out/extra/slices.lean"
    echo 'end'
    echo 'end Perennial.slices'
} > "$out/SearchCode.lean"
cmp "$root/lean-goose/SearchCode.lean" "$out/SearchCode.lean"
translate() {
    "$out/$1" -out "$out/$2" -configdir "$root/lean-goose/Code" \
        -dir "$root" -lean-root crypto/sha3= -lean-root github.com/roasbeef/libp521= ./internal/curve . ./bip32 ./schnorr ./schnorr/musig2
    for pkg in $packages; do
        cmp "$root/lean-goose/$2/$pkg.lean" "$out/$2/$pkg.lean"
    done
}
translate goose Code
translate proofgen GeneratedProof
for name in Field Shake Spec ScalarBytes PackedBytes TangentState PointModel TangentWords BucketModel SignTrace HDTrace PublicTrace RowModel WeightModel ShareModel RoundModel FinishModel Drafts Compact BatchDraws BatchOutcome RoundInputs StartModel SessionModel; do
    lean -DwarningAsError=true --root="$root/lean" -o "$out/$name.olean" "$root/lean/$name.lean"
done
compile() {
    lean -DwarningAsError=true --root="$root/lean-goose" \
        -o "$out/$1.olean" "$root/lean-goose/$1.lean"
}
compile Code/crypto/sha3
mkdir -p "$out/GeneratedProof/crypto"
compile GeneratedProof/crypto/sha3
for pkg in $packages; do
    compile "Code/$pkg"
    compile "GeneratedProof/$pkg"
done
for name in Correction Mac Parameters LimbAdd ScalarBit FieldAdd Reduce Product Square \
        FieldMul FieldSquare Squares Inverse FieldSub \
        PointOps Element PointAdd ScalarOps PointChoose Lookup BuildRows TangentAlias TangentBody PointMul \
        Montgomery ScalarMul Encode Decode DecodeValue Wide DecodeLoop ParseScalar PointEqual Lift \
        SignedDigit MulBase Initialize Compressed PublicKey KeyBytes ChainCode CompactSignature SignatureBytes \
        KeyInit KeyMethods NodeKind PrivateNode Frame Expand CompactWire BindMessage Partial Signature \
        HashScalar Split ParsePoint PackedPoint EvenKey XOnly Challenge ParseKeys KeyPair AddGenerator Verify VerifyPublic NodePublic Master \
        CustomNonce SessionRead SessionOptions PublicNonce SessionInit Consume NonceGuard Start CheckPartial SigningRound \
        Combine NonceGen SignFromStart ContextKeys PartialIO NewPrivateKey Sign PreVerify PreSign Adapt AdaptVerified Extract SignPublic SignWire SchnorrResult Prepare RowWire \
        ChildIndex Derive HDWire MasterWire PublicWire ChildCalls CombineSig MultiScalar Scan WeightedRows PublicBatch WeightWire Group NewSession SearchCode Search Register NewContext Roster ShareRoster SignRoster CollectRoster \
        ContextRoster OpenRound PendingRegister PendingSign PendingNonce ShareWire RoundWire CheckedRound CachedSignature FinishWire Collection BatchOrder BatchReturn OriginalRound Admission StartWire SessionWire SessionCalls AbortedRound \
        PreSignatureBytes PrePublic AdaptPublic AdaptCheckedPublic Reservation Audit; do
    compile "$name"
done
echo "Verified the snapshots, models, Go proofs and axiom audit."
