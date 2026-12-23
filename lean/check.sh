#!/bin/sh
# Regenerate the successful transcripts from the executable Lean specification.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for unit in Field Shake Spec Packed ScalarBytes PackedBytes SecurityTranscript WideScalar Drafts MuSigExtensions HDOracle MuSigNonceROM MuSigPrior SchnorrNonceROM Arithmetic Adaptor Compact SHA256 Waystone; do
    lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
# Draft 1 is frozen at the common parent of the encoding experiments.
# Check its inline proofs against that source and retain the old Go fixtures.
v1=514e95eb571c7954e773dbfc6953d51299dde70a
mkdir "$out/v1"
git -C .. archive "$v1" lean lean-vcv testdata | tar -x -C "$out/v1"
for mode in shake256 session preprocess hd adaptor; do
    cmp "$out/v1/testdata/$mode.txt" "../testdata/$mode.txt"
done
lean -DwarningAsError=true --run CheckExamples.lean "$out/v1"
lean -DwarningAsError=true --run CheckDrafts.lean
lean -DwarningAsError=true --run Vectors.lean > "$out/shake256.txt"
cmp "$out/shake256.txt" ../testdata/masked521/shake256.txt
lean -DwarningAsError=true --run Vectors.lean tweaked > "$out/tweaked.txt"
cmp "$out/tweaked.txt" ../testdata/masked521/tweaked.txt
lean -DwarningAsError=true --run Vectors.lean session > "$out/session.txt"
cmp "$out/session.txt" ../testdata/masked521/session.txt
lean -DwarningAsError=true --run Vectors.lean preprocess > "$out/preprocess.txt"
cmp "$out/preprocess.txt" ../testdata/masked521/preprocess.txt
lean -DwarningAsError=true --run Vectors.lean hd > "$out/hd.txt"
cmp "$out/hd.txt" ../testdata/masked521/hd.txt
lean -DwarningAsError=true --run Vectors.lean adaptor > "$out/adaptor.txt"
cmp "$out/adaptor.txt" ../testdata/masked521/adaptor.txt
lean -DwarningAsError=true --run GenerateOrder.lean > "$out/Order.lean"
cmp "$out/Order.lean" Order.lean

# Compare the independent, success-only oracle with the same packed fixtures.
for mode in shake256 session preprocess hd adaptor tweaked; do
    lean -DwarningAsError=true --run PackedVectors.lean "$mode" > "$out/packed-$mode.txt"
    cmp "$out/packed-$mode.txt" "../testdata/masked521/$mode.txt"
done

# Repack the final signatures only. Both generators must agree byte for byte.
for mode in shake256 session preprocess adaptor tweaked; do
    for generator in Vectors PackedVectors; do
        lean -DwarningAsError=true --run "$generator.lean" "$mode" --compact > "$out/compact-$mode.txt"
        cmp "$out/compact-$mode.txt" "../testdata/masked521/compact131/$mode.txt"
    done
done

# The Waystone oracle uses its own headers and signing transcript.
for mode in signing expanded session preprocess tweaked adaptor; do
    lean -DwarningAsError=true --run WaystoneVectors.lean "$mode" > "$out/waystone-$mode.txt"
    cmp "$out/waystone-$mode.txt" "../testdata/waystone/$mode.txt"
done
