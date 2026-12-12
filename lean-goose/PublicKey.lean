import Compressed
import ParseScalar
import Initialize

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

-- The secret scalar must be canonical and nonzero. For a valid key,
-- use the generator table published by the curve initializer.
theorem wp_PublicKey (bs : List w8) (len : bs.length = 66)
    [go.IsStrictlyComparable scalar.ty scalar] :
    {{ curveReady (GF := GF) }}
      (App (Val (@! PublicKey)) (Val #(array.mk 66 bs)))
    {{ (out : GoArray w8 67) (ok : Bool), RET (PairV #out #ok);
      ⌜if wideValue bs < n ∧ wideValue bs ≠ 0 then
          Compressed (Triple.accumulate (wideValue bs) 105) out ok
        else ok = false ∧ out = zero_val (GoArray w8 67)⌝ }} := by
  wp_start as #ready
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_parseScalar bs len as %d %ok %parsed
  unfold Parsed at parsed
  split at parsed
  · rename_i small
    obtain ⟨rfl,size,value⟩ := parsed
    have le : n < p := by decide
    have hd : Encodes d (wideValue bs) :=
      ⟨size,show decodeWords d < p from value.symm ▸ Nat.lt_trans small le,value⟩
    have zero : Encodes (zero_val scalar) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
    haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
      (t := scalar.ty) (V := scalar) d (zero_val scalar))
    wp_auto
    wp_if_destruct
    · have z := (hd.equal zero).mp rfl
      iapply HΦ
      ipureintro
      rw [ite_eq_right (fun h => h.2 z)]
      exact ⟨rfl,rfl⟩
    · have nz := mt (hd.equal zero).mpr Hif
      obtain ⟨ds⟩ := d
      wp_apply wp_mulBase_ready ds size $$ ready as %q %hq
      wp_apply wp_compressed q _ hq as %out %ok %h
      iapply HΦ
      ipureintro
      rw [ite_eq_left ⟨small,nz⟩,← value]
      exact h
  · rename_i large
    obtain ⟨rfl,_⟩ := parsed
    wp_auto
    iapply HΦ
    ipureintro
    rw [ite_eq_right (fun h => large h.1)]
    exact ⟨rfl,rfl⟩

end
end Perennial
