import Signature
import Verify

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

-- Adapt retains R exactly. It checks the encoding and the scalar ranges.
-- AdaptVerified additionally binds the secret to T and verifies the result.
def adaptResult (pre secret : List w8) (out : GoArray w8 132) (ok : Bool) : Prop :=
  let z := wideValue (pre.drop 66)
  let t := wideValue secret
  if z < n ∧ t < n ∧ t ≠ 0 ∧ PackedValid (pre.take 66) then
    ok = true ∧ transcriptBytes out.arr =
      transcriptBytes (pre.take 66) ++ be 66 ((z+t)%n)
  else ok = false ∧ out = zero_val (GoArray w8 132)

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

theorem wp_adapt (pre secret : List w8) (len : pre.length = 132) (width : secret.length = 66)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable scalar.ty scalar] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (Val (@! Adapt)) (Val #(array.mk 132 pre))) (Val #(array.mk 66 secret)))
    {{ (out : GoArray w8 132) (ok : Bool), RET (PairV #out #ok); ⌜adaptResult pre secret out ok⌝ }} := by
  wp_start
  wp_auto
  let src := slice.mk pre_ptr (W64 132) (W64 132)
  ihave data := slice_array pre_ptr 132 (array.mk 132 pre) (by simp [len]) $$ pre
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  icases (ownSlice_split_all (W64 66) src (DFrac.own 1) pre limit).1 $$ data with ⟨left,right⟩
  have ln : (pre.take 66).length = 66 := by simp [len]
  have rn : (pre.drop 66).length = 66 := by simp [len]
  rw [show sint.nat (W64 66) = 66 by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) pre_ptr) (W64 132 - W64 66)
      (W64 132 - W64 66) = slice.slice src w8 (W64 66) (W64 132) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) rn $$ right as right
  wp_apply wp_parseScalar _ rn as %z %ok %hz
  wp_apply wp_parseScalar secret width as %t %valid %ht
  unfold Parsed at hz ht
  split at hz
  case isFalse bad =>
    rw [hz.1]
    wp_auto
    iapply HΦ
    ipureintro
    simp [adaptResult,bad]
  rename_i smallZ
  rw [hz.1]
  split at ht
  case isFalse bad =>
    rw [ht.1]
    wp_auto
    iapply HΦ
    ipureintro
    simp [adaptResult,bad]
  rename_i smallT
  rw [ht.1]
  have zero : Encodes (zero_val scalar) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
  have et : Encodes t (wideValue secret) := ⟨ht.2.1,by
    change decodeWords t < p; rw [ht.2.2]; exact Nat.lt_trans smallT (by decide),ht.2.2⟩
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := scalar.ty) (V := scalar) t (zero_val scalar))
  wp_auto
  wp_if_destruct
  · have eq := (et.equal zero).mp rfl
    iapply HΦ
    ipureintro
    simp [adaptResult,eq]
  have nz := mt (et.equal zero).mpr Hif
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) pre_ptr) (W64 66 - W64 0)
    (W64 132 - W64 0) = slice.slice src w8 (W64 0) (W64 66) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) ln $$ left as left
  wp_apply wp_ValidPacked _ ln convert66
  by_cases good : PackedValid (pre.take 66)
  case neg =>
    rw [decide_eq_false good]
    wp_auto
    iapply HΦ
    ipureintro
    rw [adaptResult,ite_eq_right (fun h => good h.2.2.2)]
    exact ⟨rfl,rfl⟩
  rw [decide_eq_true good]
  wp_auto
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) pre_ptr) (W64 66 - W64 0)
    (W64 132 - W64 0) = slice.slice src w8 (W64 0) (W64 66) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) ln $$ left as left
  have ez : Limbs.valOf z.arr = wideValue (pre.drop 66) := hz.2.2
  have ev : Limbs.valOf t.arr = wideValue secret := ht.2.2
  wp_method_call
  wp_auto
  wp_apply wp_scalar_add z.arr t.arr hz.2.1 ht.2.1 (by omega) as %sum
  wp_apply wp_signature _ _ ln sum.1 as %sig %wire
  iapply HΦ
  ipureintro
  rw [adaptResult,ite_eq_left ⟨smallZ,smallT,nz,good⟩]
  refine ⟨rfl,?_⟩
  rw [← ez,← ev,← sum.2]
  exact wire

end
end Perennial
