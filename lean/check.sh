#!/bin/sh
# Regenerate the successful transcripts from the executable Lean specification.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for unit in Field Shake Spec Packed ScalarBytes SecurityTranscript WideScalar Drafts HDOracle MuSigNonceROM MuSigPrior SchnorrNonceROM Arithmetic Adaptor; do
    lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
lean -DwarningAsError=true --run CheckExamples.lean
lean -DwarningAsError=true --run CheckDrafts.lean
lean -DwarningAsError=true --run Vectors.lean > "$out/shake256.txt"
cmp "$out/shake256.txt" ../testdata/shake256.txt
lean -DwarningAsError=true --run Vectors.lean session > "$out/session.txt"
cmp "$out/session.txt" ../testdata/session.txt
lean -DwarningAsError=true --run Vectors.lean preprocess > "$out/preprocess.txt"
cmp "$out/preprocess.txt" ../testdata/preprocess.txt
lean -DwarningAsError=true --run Vectors.lean hd > "$out/hd.txt"
cmp "$out/hd.txt" ../testdata/hd.txt
lean -DwarningAsError=true --run Vectors.lean adaptor > "$out/adaptor.txt"
cmp "$out/adaptor.txt" ../testdata/adaptor.txt
lean -DwarningAsError=true --run GenerateOrder.lean > "$out/Order.lean"
cmp "$out/Order.lean" Order.lean

# Replay the packed draft separately so the original vectors stay frozen.
for mode in shake256 session preprocess hd adaptor; do
    lean -DwarningAsError=true --run PackedVectors.lean "$mode" > "$out/packed-$mode.txt"
    cmp "$out/packed-$mode.txt" "../testdata/packed/$mode.txt"
done
