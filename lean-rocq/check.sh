#!/bin/sh
# Run in the Rocq switch with a disposable Waystone checkout. Keep the
# export and local proof artifacts together so they can be inspected.
set -eu

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
src=$(CDPATH='' cd -- "${1:?expected the path to libsecp}/verif" && pwd)
exporter=${2:?expected the absolute path to lean4export}
case "$exporter" in
    /*) ;;
    *) echo 'Please supply the absolute path to lean4export.' >&2; exit 2 ;;
esac

# Check the generated Clight before using any of the C contracts.
# Regeneration is a separate, explicit operation in the external tree.
(
    cd "$src"
    test -f fe_ge.c
    test -f pre_g.c
    test -f pre_gen.c
    sh check.sh
    make Makefile.coq
    make -j "${JOBS:-4}" -f Makefile.coq Schnorr_props.vo Sha256.vo \
        verif_sk_pubkey_parse.vo verif_ss_verify.vo
)

work=$(mktemp -d)
echo "Proof artifacts in $work"
(
    cd "$here/../lean"
    lake build WaystoneRefinement WaystoneConcrete
    lake env "$exporter" WaystoneDecision -- \
        WaystoneWire.scalar WaystoneWire.pointBytes WaystoneWire.accepts \
        WaystoneDecision.accepts > "$work/wire.out"
    lake env "$exporter" WaystoneConcrete -- \
        P521.Waystone.Refinement.concrete > "$work/concrete.out"
)

cd "$work"
for unit in Imported Encoding WireConstants Codec Parse VerifyCanonical Equivalence \
    AffineGroup HashOps HashBridge ByteLists HashExamples Decision \
    NatHash NatDigest NatDecision CVerifier \
    Concrete LeanNat LeanDivision LeanBitwise LeanLists LeanIntegers \
    Mirror LeanWire LeanCodec LeanGroup LeanDigest LeanDecision \
    ConcreteBytes ConcreteVerifier
do
    cp "$here/$unit.v" .
    rocq compile -Q "$src" fv521 "$unit.v"
done

# Recheck the compiled terms, including every transitive dependency.
rocqchk -silent -bytecode-compiler yes -Q "$src" fv521 CVerifier HashExamples ConcreteVerifier
