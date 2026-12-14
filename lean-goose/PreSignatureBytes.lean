import ParseKeys
import SignatureBytes

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

open github_com.roasbeef.libp521
open P521 P521.Spec

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2048

theorem wp_preSignature_bytes (k : PreSignature) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (k @!! PreSignature.ty @!! go!"Serialize")) (Val #()))
    {{ (s : GoSlice), RET #s; s ↦* k.data'.arr ∗
      ⌜s.len = W64 132 ∧ s.cap = W64 132⌝ }} := by
  wp_start
  wp_auto
  iStructNamed p
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
    show W64 132 - W64 0 = W64 132 from rfl]
  iapply HΦ
  isplitl [data]
  · iapply owned_bytes _ 132 k.data' (by decide)
    iexact data
  ipureintro
  exact ⟨rfl,rfl⟩

theorem wp_parsePreSignature_length (b : GoSlice) (bad : b.len ≠ W64 132) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (@! ParsePreSignature)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      parseFailure l err (go!"invalid pre-signature length") }} := by
  wp_start
  wp_auto
  rw [decide_eq_false bad]
  wp_auto
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

-- Parsing checks the packed point and scalar. Verification also
-- checks the equation against the message, signing key and adaptor point.
theorem wp_parsePreSignature (b : GoSlice) (xs : List w8) (dq : DFrac)
    (len : xs.length = 132) (convert132 : SliceArraySpec (GF := GF) 132)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable internal.curve.scalar.ty internal.curve.scalar] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗ b ↦*{dq} xs }}
      (App (Val (@! ParsePreSignature)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); b ↦*{dq} xs ∗
      if PackedValid (xs.take 66) ∧ wideValue (xs.drop 66) < n then
        l ↦ PreSignature.mk (array.mk 132 xs) ∗ ⌜err = interface.nil⌝
      else parseFailure l err (go!"noncanonical pre-signature") }} := by
  wp_start as src
  ihave %dims := ownSlice_len _ _ _ $$ src
  have full : b.len = W64 132 := by word
  wp_auto
  rw [full]
  wp_auto
  wp_apply convert132 b _ dq len $$ src as src
  wp_apply wp_ValidSignature xs len convert66
  wp_if_destruct
  · rw [show ((132 : Nat) : Int) = 132 by rfl]
    wp_auto
    iapply HΦ
    rw [ite_eq_left Hif]
    iframe
    ipureintro
    rfl
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    rw [ite_eq_right Hif]
    iframe
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩

end
end Perennial
