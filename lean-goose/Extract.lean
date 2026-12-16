import Verify

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 9000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2048

-- Extraction checks both response scalars and the shared packed nonce.
-- The final comparison rejects infinity even for an all-zero adaptor.
def extractResult (pre sig adaptor : List w8) (out : GoArray w8 66) (ok : Bool) : Prop :=
  let z := wideValue (pre.drop 66)
  let s := wideValue (sig.drop 66)
  let t := (s+n-z)%n
  if z < n ∧ s < n ∧ PackedValid (pre.take 66) ∧ pre.take 66 = sig.take 66 ∧
      nonceMatches (Triple.accumulate t 105) adaptor then
    ok = true ∧ transcriptBytes out.arr = be 66 t
  else ok = false ∧ out = zero_val (GoArray w8 66)

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

theorem wp_Extract (pre sig adaptor : List w8)
    (lp : pre.length = 132) (ls : sig.length = 132) (_la : adaptor.length = 66)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ curveReady (GF := GF) }}
      (App (App (App (Val (@! Extract)) (Val #(array.mk 132 pre)))
        (Val #(array.mk 132 sig))) (Val #(array.mk 66 adaptor)))
    {{ (out : GoArray w8 66) (ok : Bool), RET (PairV #out #ok);
      ⌜extractResult pre sig adaptor out ok⌝ }} := by
  wp_start as #ready
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  let ps := slice.mk pre_ptr (W64 132) (W64 132)
  ihave pdata := slice_array pre_ptr 132 (array.mk 132 pre) (by simp [lp]) $$ pre
  icases (ownSlice_split_all (W64 66) ps (DFrac.own 1) pre limit).1 $$ pdata
    with ⟨pl,pr⟩
  let ss := slice.mk sig_ptr (W64 132) (W64 132)
  ihave sdata := slice_array sig_ptr 132 (array.mk 132 sig) (by simp [ls]) $$ sig
  icases (ownSlice_split_all (W64 66) ss (DFrac.own 1) sig limit).1 $$ sdata
    with ⟨sl,sr⟩
  have plen : (pre.take 66).length = 66 := by simp [lp]
  have slen : (sig.take 66).length = 66 := by simp [ls]
  have zlen : (pre.drop 66).length = 66 := by simp [lp]
  have rlen : (sig.drop 66).length = 66 := by simp [ls]
  rw [show sint.nat (W64 66) = 66 by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) pre_ptr) (W64 132 - W64 66)
      (W64 132 - W64 66) = slice.slice ps w8 (W64 66) (W64 132) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) zlen $$ pr as pr
  wp_apply wp_parseScalar _ zlen as %z %ok %pz
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) sig_ptr) (W64 132 - W64 66)
      (W64 132 - W64 66) = slice.slice ss w8 (W64 66) (W64 132) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) rlen $$ sr as sr
  wp_apply wp_parseScalar _ rlen as %s %valid %psig
  unfold Parsed at pz psig
  split at pz
  case isFalse bad =>
    obtain ⟨rfl,_⟩ := pz
    wp_auto
    iapply HΦ
    ipureintro
    simp [extractResult,bad]
  rename_i hz
  obtain ⟨rfl,lz,vz⟩ := pz
  split at psig
  case isFalse bad =>
    obtain ⟨rfl,_⟩ := psig
    wp_auto
    iapply HΦ
    ipureintro
    simp [extractResult,bad]
  rename_i hs
  obtain ⟨rfl,lt,vs⟩ := psig
  wp_auto
  have firstPart : slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) pre_ptr) (W64 66 - W64 0)
      (W64 132 - W64 0) = slice.slice ps w8 (W64 0) (W64 66) := rfl
  rw [firstPart]
  wp_apply convert66 _ _ (DFrac.own 1) plen $$ pl as pl
  wp_apply wp_ValidPacked _ plen convert66
  by_cases good : PackedValid (pre.take 66)
  case neg =>
    rw [decide_eq_false good]
    wp_auto
    iapply HΦ
    ipureintro
    simp [extractResult,good]
  rw [decide_eq_true good]
  wp_auto
  rw [firstPart]
  wp_apply convert66 _ _ (DFrac.own 1) plen $$ pl as pl
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) sig_ptr) (W64 66 - W64 0)
      (W64 132 - W64 0) = slice.slice ss w8 (W64 0) (W64 66) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) slen $$ sl as sl
  by_cases same : pre.take 66 = sig.take 66
  case neg =>
    have diff : array.mk 66 (pre.take 66) ≠ array.mk 66 (sig.take 66) :=
      fun eq => same (congrArg (fun a : GoArray w8 66 => a.arr) eq)
    rw [decide_eq_false diff]
    wp_auto
    iapply HΦ
    ipureintro
    simp [extractResult,same]
  rw [decide_eq_true (congrArg (array.mk 66) same)]
  wp_auto
  obtain ⟨zw⟩ := z
  obtain ⟨sw⟩ := s
  change Limbs.valOf zw = wideValue (pre.drop 66) at vz
  change Limbs.valOf sw = wideValue (sig.drop 66) at vs
  wp_method_call
  wp_auto
  wp_apply wp_scalar_neg zw lz (by omega) as %neg
  have hneg : Limbs.valOf (Limbs.scalarNeg zw) < n :=
    neg.2.symm ▸ Nat.mod_lt _ (by decide : 0 < n)
  wp_method_call
  wp_auto
  wp_apply wp_scalar_add sw _ lt neg.1 (by omega) as %sum
  let t := (wideValue (sig.drop 66)+n-wideValue (pre.drop 66))%n
  have value : Limbs.valOf (Limbs.scalarAdd sw (Limbs.scalarNeg zw)) = t := by
    rw [sum.2,neg.2,Nat.add_mod_mod,vs,vz,← Nat.add_sub_assoc (Nat.le_of_lt hz)]
  wp_apply wp_mulBase_ready _ sum.1 $$ ready as %q %hq
  change PointEncodes q (Triple.accumulate (Limbs.valOf (Limbs.scalarAdd sw (Limbs.scalarNeg zw))) 105) at hq
  rw [value] at hq
  wp_apply wp_packed q _ hq convert66 as %got %finite %enc
  unfold Packed at enc
  split at enc
  · rename_i inf
    rw [enc.1]
    wp_auto
    iapply HΦ
    ipureintro
    have unmatched : nonceMatches (Triple.accumulate t 105) adaptor ≠ true := by
      simp [nonceMatches,inf]
    unfold extractResult
    rw [ite_eq_right (fun h => unmatched h.2.2.2.2)]
    exact ⟨rfl,rfl⟩
  rename_i nz
  rw [enc.1]
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 66 go.byte) (V := GoArray w8 66) got (array.mk 66 adaptor))
  wp_auto
  have matched : nonceMatches (Triple.accumulate t 105) adaptor = true ↔
      got = array.mk 66 adaptor := by
    simp only [nonceMatches,decide_eq_true_eq,and_iff_right nz,← enc.2]
    constructor
    · intro h
      have h' := congrArg (fun a : Array UInt8 => a.toList.map UInt8.toBitVec) h
      simp [transcriptBytes,Function.comp_def] at h'
      cases got
      simp at h'
      rw [h']
    · intro h; rw [h]; rfl
  by_cases eq : got = array.mk 66 adaptor
  case neg =>
    rw [decide_eq_false eq]
    wp_auto
    iapply HΦ
    ipureintro
    unfold extractResult
    rw [ite_eq_right (fun h => eq (matched.mp h.2.2.2.2))]
    exact ⟨rfl,rfl⟩
  rw [decide_eq_true eq]
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_scalar_bytes _ sum.1
  iapply HΦ
  ipureintro
  unfold extractResult
  rw [ite_eq_left ⟨hz,hs,good,same,matched.mpr eq⟩]
  refine ⟨rfl,?_⟩
  exact (bigBytes_eq _ sum.1).trans (congrArg (be 66) value)

end
end Perennial
