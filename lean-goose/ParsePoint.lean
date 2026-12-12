import HashScalar
import Lift
import ParseScalar

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521
set_option exponentiation.threshold 2048
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]


variable [go.IsStrictlyComparable field.ty field]

-- Read the prefix separately from the 66-byte field encoding.
-- Subtraction wraps for tags zero and one, so both fail the parity check.
theorem wp_parsePoint (tag : w8) (bs : List w8) (len : bs.length = 66)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! parsePoint)) (Val #(array.mk 67 (tag :: bs))))
    {{ (q : point) (ok : Bool), RET (PairV #q #ok);
      ⌜Lifted (wideValue bs) (tag - W8 2).toNat q ok⌝ }} := by
  wp_start
  wp_auto
  let src := slice.mk buf_ptr (W64 67) (W64 67)
  ihave data := slice_array buf_ptr 67 (array.mk 67 (tag :: bs)) (by simp [len]) $$ buf
  have limit : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ 67 := by decide
  icases (ownSlice_split_all (W64 1) src (DFrac.own 1) (tag :: bs) limit).1 $$ data
    with ⟨head,tail⟩
  rw [show (tag :: bs).drop (sint.nat (W64 1)) = bs by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 1)) buf_ptr) (W64 67 - W64 1)
      (W64 67 - W64 1) = slice.slice src w8 (W64 1) (W64 67) by rfl]
  wp_apply convert66 _ bs (DFrac.own 1) len $$ tail as tail
  ihave whole : (src ↦* (tag :: bs) : IProp GF) $$ [head tail]
  · iapply (ownSlice_split_all (W64 1) src (DFrac.own 1) (tag :: bs) limit).2
    rw [show (tag :: bs).drop (sint.nat (W64 1)) = bs by rfl]
    iframe
  rw [show arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr =
    sliceIndexRef w8 (sint.Z (W64 0)) src by rfl]
  wp_apply wp_load_slice_index src (sint.Z (W64 0)) (tag :: bs) (DFrac.own 1) tag
    (by decide) $$ [whole] as whole
  · iframe; ipureintro; rfl
  wp_apply wp_lift bs len (tag - W8 2) as %q %ok %h
  iapply HΦ
  ipureintro
  exact h

theorem wp_ValidPoint (tag : w8) (bs : List w8) (len : bs.length = 66)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! ValidPoint)) (Val #(array.mk 67 (tag :: bs))))
    {{ RET #(decide ((tag = W8 2 ∨ tag = W8 3) ∧ wideValue bs < p ∧
        rootValue (wideValue bs) * rootValue (wideValue bs) % p = rhsValue (wideValue bs)));
      True }} := by
  wp_start
  wp_auto
  wp_apply wp_parsePoint tag bs len convert66 as %q %ok %h
  have valid : (tag - W8 2).toNat ≤ 1 ↔ tag = W8 2 ∨ tag = W8 3 := by
    clear h
    revert tag
    decide
  simp only [Lifted] at h
  split at h
  · rename_i good
    rw [h.1,decide_eq_true ⟨valid.mp good.2.1, good.1, good.2.2⟩]
    wp_end
  · rename_i bad
    rw [h.1,decide_eq_false (fun v => bad ⟨v.2.1,valid.mpr v.1,v.2.2⟩)]
    wp_end

-- ValidSignature checks integer ranges only. The first rejection path
-- returns before the second slice is converted.
theorem wp_ValidSignature (bs : List w8) (len : bs.length = 132)
    [go.IsStrictlyComparable scalar.ty scalar] (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! ValidSignature)) (Val #(array.mk 132 bs)))
    {{ RET #(decide (wideValue (bs.take 66) < p ∧ wideValue (bs.drop 66) < Spec.n));
       True }} := by
  wp_start
  wp_auto
  let src := slice.mk buf_ptr (W64 132) (W64 132)
  ihave data := slice_array buf_ptr 132 (array.mk 132 bs) (by simp [len]) $$ buf
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  icases (ownSlice_split_all (W64 66) src (DFrac.own 1) bs limit).1 $$ data
    with ⟨left,right⟩
  have ln : (bs.take 66).length = 66 := by simp [len]
  have rn : (bs.drop 66).length = 66 := by simp [len]
  rw [show sint.nat (W64 66) = 66 by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr) (W64 66 - W64 0)
      (W64 132 - W64 0) = slice.slice src w8 (W64 0) (W64 66) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) ln $$ left as left
  wp_apply wp_decode _ ln as %r %ok %parsed
  unfold Parsed at parsed
  split at parsed
  · rename_i valid
    rw [parsed.1]
    wp_auto
    rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) buf_ptr) (W64 132 - W64 66)
      (W64 132 - W64 66) = slice.slice src w8 (W64 66) (W64 132) by rfl]
    wp_apply convert66 _ _ (DFrac.own 1) rn $$ right as right
    wp_apply wp_ValidScalar _ rn
    simp only [valid,_root_.true_and]
    wp_end
  · rename_i invalid
    rw [parsed.1,decide_eq_false (fun v => invalid v.1)]
    wp_auto
    wp_end

end
end Perennial
