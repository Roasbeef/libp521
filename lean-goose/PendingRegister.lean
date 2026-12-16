import OpenRound

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2
open github_com.roasbeef.libp521.internal.curve (PublicNonce field)
open P521 P521.Spec

set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

local notation "nonceTy" => go.SliceType PublicNonce.ty
variable [DecidableEq PublicNonce] [go.IsStrictlyComparable PublicNonce.ty PublicNonce]
variable [go.IsStrictlyComparable field.ty field]
variable [FuncUnfold slices.Index' [nonceTy,PublicNonce.ty] (slices.Index.impl nonceTy PublicNonce.ty)]
variable [FuncUnfold slices.Contains [nonceTy,PublicNonce.ty] (slices.Contains.impl nonceTy PublicNonce.ty)]

-- A rejected pair preserves the entire pending round. A successful
-- call fills one peer position without consuming the callback.
theorem wp_register_pending (l r : Loc) (state : round) (ns : List PublicNonce)
    (sp : Spec.Profile) (early : Bool) (m : List w8) (pk : RosterKey)
    (own : PublicNonce) (ks : List RosterKey) (d k1 k2 : Nat)
    (xs ys : List w8) (hx : xs.length = 66) (hy : ys.length = 66)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    let pair := PublicNonce.mk (array.mk 66 xs) (array.mk 66 ys)
    let pending := fun st pairs => pendingRound (GF := GF) l r st pairs sp early m pk own ks d k1 k2
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      isPkgInit (PROP := IProp GF) pkg_id.slices ∗ pending state ns }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"RegisterPubNonce"))
        (Val #(array.mk 132 (xs ++ ys))))
    {{ (finished : Bool) (err : GoInterface), RET (PairV #finished #err);
      if state.numNonces' = state.nonces'.len then
        pending state ns ∗ registerError finished err (go!"all nonces already registered")
      else if PackedValid xs ∧ PackedValid ys ∧
          freshNonce state.index' state.numNonces' own ns pair then
        pending {state with numNonces' := state.numNonces' + W64 1}
          (ns.set (sint.nat (peerSlot state.index' state.numNonces')) pair) ∗
        ⌜err = interface.nil ∧ finished = decide (state.numNonces' + W64 1 = state.nonces'.len)⌝
      else pending state ns ∗ registerError finished err (go!"invalid or duplicate nonce pair") }} := by
  intro pair pending
  unfold pending pendingRound
  wp_start_folded as ⟨session,state,pairs,items,msg,calls,%facts⟩
  wp_apply wp_register l r state ns xs ys hx hy facts.1.bounds
    own facts.1.slot facts.1.localPair convert66
    $$ [$session $state $pairs] as %done %err ⟨session,rest⟩
  · iexact Hpkg3
  iapply HΦ
  by_cases full : state.numNonces' = state.nonces'.len
  · rw [ite_eq_left full,ite_eq_left full]
    icases rest with ⟨state,pairs,fail⟩
    iframe
    ipureintro
    exact facts
  rw [ite_eq_right full,ite_eq_right full]
  by_cases good : PackedValid xs ∧ PackedValid ys ∧
          freshNonce state.index' state.numNonces' own ns pair
  · unfold pair at good
    rw [ite_eq_left good,ite_eq_left good]
    simp only [List.length_set]
    icases rest with ⟨state,pairs,result⟩
    iframe
    ipureintro
    exact ⟨facts.1.register_wire full xs ys hx hy good.2.2,facts.2⟩
  · unfold pair at good
    rw [ite_eq_right good,ite_eq_right good]
    icases rest with ⟨state,pairs,fail⟩
    iframe
    ipureintro
    exact facts

end
end Perennial
