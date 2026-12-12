import Perennial.Proof.sync.atomic.Link
import MulBase
import Perennial.Proof.math.bits.Link
import Perennial.Proof.encoding.binary.Link

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- Keep the table immutable. The package predicate for the arithmetic
-- alone records the imports and places no requirements on the table.
def curveReady : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
    □ (∃ (l : Loc) (ts : List (GoArray point 16)),
      globalAddr generatorRows ↦{DFrac.discard} l ∗
      l ↦{DFrac.discard} array.mk 105 ts ∗ ⌜built ts 105⌝))

instance curveReady_persistent : Persistent (curveReady (GF := GF)) := by
  unfold curveReady
  infer_instance

-- Package initialization lies outside the one-shot hash interface.
def SHA3InitSpec (get : GoString → IProp GF) : Prop :=
    {{ ownInitializing get }}
      (App (Val crypto.sha3.initialize') (Val #()))
    {{ RET #(); ownInitializing get ∗ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha3 }}

-- Constructing the profile selects a function value without invoking it.
theorem wp_shakeProfile :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! ShakeProfile)) (Val #()))
    {{ RET #(Profile.mk (go!"SHAKE256") (functions crypto.sha3.SumSHAKE256 [])); True }} := by
  wp_start
  wp_auto
  wp_end

-- A fresh call allocates the global, initializes the imports and runs
-- the builder. A repeated call retrieves the same persistent predicate.
theorem wp_curve_init (get : GoString → IProp GF)
    (h : get pkg_id.github_com.roasbeef.libp521.internal.curve = curveReady)
    (hb : GetIsPkgInitProp pkg_id.encoding.binary get)
    (hm : GetIsPkgInitProp pkg_id.math.bits get)
    (ha : GetIsPkgInitProp pkg_id.sync.atomic get) (sha : SHA3InitSpec get) :
    {{ ownInitializing get }}
      (App (Val github_com.roasbeef.libp521.internal.curve.initialize') (Val #()))
    {{ RET #(); ownInitializing get ∗ curveReady }} := by
  wp_start as Hown
  iapply wp_package_init (heq := h) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := Loc) generatorRows
    (go.PointerType (go.ArrayType 105 (go.ArrayType 16 point.ty))) as glob
  wp_apply sync.atomic.wp_initialize' _ ha $$ Hown as ⟨Hown,#atomic⟩
  wp_apply math.bits.wp_initialize' _ hm $$ Hown as ⟨Hown,#bits⟩
  wp_apply encoding.binary.wp_initialize' _ hb $$ Hown as ⟨Hown,#binary⟩
  unfold SHA3InitSpec at sha
  wp_apply sha $$ Hown as ⟨Hown,#sha3⟩
  ihave #ready : (isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve) $$ []
  · is_pkg_init_finish
  iapply wp_fupd
  wp_apply wp_buildRows as %l rows
  icases rows with ⟨%ts,table,%ht⟩
  ipersist glob
  ipersist table
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal ()
  iframe Hown
  imodintro
  iunfold curveReady
  iframe ready
  imodintro
  iexists l,ts
  iframe glob table
  ipureintro
  exact ht

-- A caller can reuse the published table without exclusive ownership.
theorem wp_mulBase_ready (xs : List w64) (hx : xs.length = 9) :
    {{ curveReady (GF := GF) }}
      (App (Val (@! mulBase)) (Val #(array.mk 9 xs)))
    {{ (r : point), RET #r;
        ⌜PointEncodes r (P521.Spec.Triple.accumulate (decodeWords (array.mk 9 xs)) 105)⌝ }} := by
  wp_start_folded as H
  iunfold curveReady at H
  icases H with ⟨#pkg,#stored⟩
  icases stored with ⟨%l,%ts,glob,table,%ht⟩
  ihave pre : (isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      globalAddr generatorRows ↦{DFrac.discard} l ∗ l ↦{DFrac.discard} array.mk 105 ts) $$ [glob table]
  · iframe pkg glob table
  wp_apply wp_mulBase DFrac.discard l ts xs hx ht $$ pre as %r ⟨_,_,%hr⟩
  iapply HΦ
  ipureintro
  exact hr

end
end Perennial
