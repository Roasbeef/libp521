import ParseKeys

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open P521 P521.Spec

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.Assumptions]

theorem wp_key_pair_length (b : GoSlice) (bad : b.len ≠ W64 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (@! PrivKeyFromBytes)) (Val #b))
    {{ RET (PairV #Loc.null #Loc.null); True }} := by
  wp_start
  wp_auto
  wp_apply wp_parsePrivate_length b bad as %l %err failed
  iunfold parseFailure at failed
  icases failed with ⟨%e,%h,-⟩
  rw [h.2]
  wp_auto
  wp_end

-- Successful parsing transfers the owned scalar into the public key
-- derivation proof. A rejected scalar returns two nil pointers.
theorem wp_key_pair (b : GoSlice) (bs : List w8) (dq : DFrac)
    (len : bs.length = 66) (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable internal.curve.scalar.ty internal.curve.scalar] :
    {{ keysReady (GF := GF) ∗ b ↦*{dq} bs }}
      (App (Val (@! PrivKeyFromBytes)) (Val #b))
    {{ (l r : Loc), RET (PairV #l #r); b ↦*{dq} bs ∗
      if wideValue bs ≠ 0 ∧ wideValue bs < n then
        l ↦ PrivateKey.mk (array.mk 66 bs) ∗
        ∃ (out : GoArray w8 67) (ok : Bool),
          ⌜Compressed (Triple.accumulate (wideValue bs) 105) out ok⌝ ∗
          (if ok then r ↦ PublicKey.mk out else ⌜r = Loc.null⌝)
      else ⌜l = Loc.null ∧ r = Loc.null⌝ }} := by
  wp_start as ⟨#ready,src⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 $$ []
  · iunfold keysReady at ready
    icases ready with ⟨pkg,-⟩
    iexact pkg
  wp_auto
  wp_apply wp_parsePrivate b bs dq len convert66 $$ [$src] as %l %err ⟨src,parsed⟩
  by_cases valid : wideValue bs ≠ 0 ∧ wideValue bs < n
  · rw [ite_eq_left valid]
    icases parsed with ⟨priv,%ok⟩
    rw [ok]
    wp_auto
    wp_apply wp_pubKey l _ (DFrac.own 1) $$ [$ready $priv] as %r ⟨priv,%pub,%good,%h,res⟩
    iapply HΦ
    rw [ite_eq_left valid]
    iframe
    ipureintro
    have goodInput : wideValue bs < n ∧ wideValue bs ≠ 0 := ⟨valid.2,valid.1⟩
    simpa only [ite_eq_left goodInput] using h
  · rw [ite_eq_right valid]
    iunfold parseFailure at parsed
    icases parsed with ⟨%e,%h,-⟩
    rw [h.2]
    wp_auto
    iapply HΦ
    rw [ite_eq_right valid]
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩

end
end Perennial
