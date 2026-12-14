import Adapt

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

-- A caller only gets a signature after checking the supplied point and
-- excluding a zero pre-signing nonce. The last check uses the same
-- message, key and 132 bytes that an ordinary verifier receives.
def checkedAdaptResult (sp : Spec.Profile) (pk m adaptor pre secret : List w8)
    (out : GoArray w8 132) (ok : Bool) : Prop :=
  let fail := ok = false ∧ out = zero_val (GoArray w8 132)
  let t := wideValue secret
  if t < n ∧ nonceMatches (Triple.accumulate t 105) adaptor ∧ pre.take 66 ≠ adaptor then
    ∃ sig valid, adaptResult pre secret sig valid ∧
      if valid && verifyTriple sp pk m sig.arr then ok = true ∧ out = sig else fail
  else fail

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

theorem wp_adaptVerified (pr : github_com.roasbeef.libp521.internal.curve.Profile)
    (sp : Spec.Profile) (pk adaptor pre secret : List w8)
    (hp : pk.length = 66) (len : pre.length = 132) (width : secret.length = 66)
    (msg : GoSlice) (m : List w8)
    (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 98))
    (convert98 : SliceArraySpec (GF := GF) 98)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable scalar.ty scalar]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ curveReady (GF := GF) ∗ msg ↦* m }}
      (App (App (App (App (App
        (Val (pr @!! github_com.roasbeef.libp521.internal.curve.Profile.ty @!! go!"AdaptVerified"))
        (Val #(array.mk 66 pk))) (Val #msg)) (Val #(array.mk 66 adaptor)))
        (Val #(array.mk 132 pre))) (Val #(array.mk 66 secret)))
    {{ (out : GoArray w8 132) (ok : Bool), RET (PairV #out #ok);
      msg ↦* m ∗ ⌜checkedAdaptResult sp pk m adaptor pre secret out ok⌝ }} := by
  wp_start as ⟨#ready,message⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_parseScalar secret width as %t %ok %ht
  have size : t.arr.length = 9 := by
    unfold Parsed at ht
    split at ht
    · exact ht.2.1
    · rw [ht.2]; rfl
  wp_apply wp_mulBase_ready t.arr size $$ ready as %q %hq
  wp_apply wp_packed q _ hq convert66 as %c %valid %enc
  unfold Parsed at ht
  split at ht
  case isFalse bad =>
    rw [ht.1]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp [checkedAdaptResult,bad]
  rename_i small
  rw [ht.1]
  change Packed (Triple.accumulate (decodeWords t) 105) c valid at enc
  rw [ht.2.2] at enc
  have matchT : nonceMatches (Triple.accumulate (wideValue secret) 105) adaptor = true ↔
      valid = true ∧ c = array.mk 66 adaptor := by
    unfold Packed at enc
    unfold nonceMatches
    rw [decide_eq_true_eq]
    split at enc
    · rename_i inf
      simp [inf,enc.1]
    · rename_i nz
      rw [and_iff_right nz,enc.1,and_iff_right rfl,← enc.2]
      constructor
      · intro h
        have e := congrArg (fun a : Array UInt8 => a.toList.map UInt8.toBitVec) h
        simp [transcriptBytes,Function.comp_def] at e
        cases c
        simp at e
        rw [e]
      · intro h; rw [h]; rfl
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 66 go.byte) (V := GoArray w8 66) c (array.mk 66 adaptor))
  cases valid
  case false =>
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp [checkedAdaptResult,matchT]
  wp_auto
  by_cases binds : c = array.mk 66 adaptor
  case neg =>
    rw [decide_eq_false binds]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp [checkedAdaptResult,matchT,binds]
  rw [decide_eq_true binds]
  wp_auto
  let src := slice.mk pre_ptr (W64 132) (W64 132)
  ihave data := slice_array pre_ptr 132 (array.mk 132 pre) (by simp [len]) $$ pre
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  icases (ownSlice_split_all (W64 66) src (DFrac.own 1) pre limit).1 $$ data with ⟨left,right⟩
  have ln : (pre.take 66).length = 66 := by simp [len]
  rw [show sint.nat (W64 66) = 66 by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) pre_ptr) (W64 66 - W64 0)
      (W64 132 - W64 0) = slice.slice src w8 (W64 0) (W64 66) by rfl]
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 66 go.byte) (V := GoArray w8 66) (array.mk 66 (pre.take 66)) (array.mk 66 adaptor))
  wp_apply convert66 _ _ (DFrac.own 1) ln $$ left as left
  wp_if_destruct
  · iapply HΦ
    iframe
    ipureintro
    simp [checkedAdaptResult,show pre.take 66 = adaptor from congrArg GoArray.arr Hif]
  ihave whole : (src ↦* pre : IProp GF) $$ [left right]
  · iapply (ownSlice_split_all (W64 66) src (DFrac.own 1) pre limit).2
    rw [show sint.nat (W64 66) = 66 by rfl]
    iframe
  rw [ownSlice_unseal]
  iunfold ownSliceDef at whole
  icases whole with (nil | ⟨arr,_⟩)
  · icases nil with %h
    have e := congrArg (fun s : GoSlice => s.len) h.1
    exact False.elim ((by decide : W64 132 ≠ W64 0) e)
  rw [← ownSlice_unseal]
  rw [show sint.Z src.len = 132 by rfl]
  wp_auto
  wp_apply wp_adapt pre secret len width convert66 as %sig %success %adapted
  have good : nonceMatches (Triple.accumulate (wideValue secret) 105) adaptor = true :=
    matchT.mpr ⟨rfl,binds⟩
  have diff : pre.take 66 ≠ adaptor := by
    intro e
    exact Hif (congrArg (array.mk 66) e)
  cases success
  case false =>
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    rw [checkedAdaptResult,ite_eq_left ⟨small,good,diff⟩]
    exact ⟨sig,false,adapted,rfl,rfl⟩
  ihave %sl := array_len _ _ _ _ $$ sig
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_verify pr sp pk sig.arr hp (by omega) msg m hid primitive convert98 convert66
    $$ [$ready $message] as message
  cases verified : verifyTriple sp pk m sig.arr <;> wp_auto
  all_goals
    iapply HΦ
    iframe
    ipureintro
    rw [checkedAdaptResult,ite_eq_left ⟨small,good,diff⟩]
    refine ⟨sig,true,adapted,?_⟩
    simp [verified]

end
end Perennial
