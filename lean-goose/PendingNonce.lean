import PendingSign
import PublicNonce

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

open github_com.roasbeef.libp521.internal

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

variable [DecidableEq curve.PublicNonce]

-- PublicNonce returns the original local pair even after a peer
-- registration. The read preserves the callback and share slots.
theorem wp_pending_nonce (l r : Loc) (state : round) (ns : List curve.PublicNonce)
    (sp : P521.Spec.Profile) (early : Bool) (original : List w8)
    (key : RosterKey) (own : curve.PublicNonce) (keys : List RosterKey) (d k1 k2 : Nat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      pendingRound l r state ns sp early original key own keys d k1 k2 }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"PublicNonce")) (Val #()))
    {{ RET #(array.mk 134 (own.First'.arr ++ own.Second'.arr));
      pendingRound l r state ns sp early original key own keys d k1 k2 }} := by
  wp_start_folded as pending
  iunfold pendingRound at pending
  icases pending with ⟨session,state,pairs,items,msg,calls,%facts⟩
  have localPair := facts.1.localPair
  have size := facts.1.width own (List.mem_of_getElem? localPair)
  wp_apply wp_public_nonce l r state ns own.First'.arr own.Second'.arr size.1 size.2
    facts.1.slot.1 localPair $$ [$session $state $pairs] as ⟨session,state,pairs⟩
  iapply HΦ
  iunfold pendingRound
  iframe
  ipureintro
  exact facts

-- A conflicting message reaches the callback only for a full roster.
-- Its failure leaves no signer response and clears the callback.
theorem wp_bound_mismatch (l r : Loc) (state : round) (msg : List w8) (len : msg.length = 32)
    (ns : List github_com.roasbeef.libp521.internal.curve.PublicNonce)
    (sp : P521.Spec.Profile) (original : List w8) (wrong : msg ≠ original)
    (key : GoArray w8 67) (own : curve.PublicNonce) (keys : List (GoArray w8 67))
    (d k1 k2 : Nat) (ws : List curve.scalar) (w : curve.scalar)
    (weight : ws[sint.nat state.index']? = some w) (canonical : CanonicalScalar w)
    (full : state.numNonces' = state.nonces'.len) :
    let shares := List.replicate ns.length (zero_val ShareBytes)
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      state.group'.keys' ↦*□ keys ∗ state.group'.weights' ↦*□ ws ∗
      pendingRound l r state ns sp false original key own keys d k1 k2 }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #(array.mk 32 msg)))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      l ↦ Session.mk r ∗ r ↦ consumed state ∗ state.nonces' ↦* ns ∗
      state.shares' ↦* shares ∗ state.group'.keys' ↦*□ keys ∗ state.group'.weights' ↦*□ ws ∗
      parseFailure p err (go!"partial signing failed") }} := by
  intro shares
  wp_start_folded as ⟨keys,weights,pending⟩
  wp_apply wp_sign_pending l r state msg len ns sp false original key own keys d k1 k2 ws w
    weight canonical full $$ [$keys $weights $pending]
    as %p %err ⟨session,pairs,keys,weights,_,%z,%ok,%result,rest⟩
  · iexact Hpkg2
  have failed : ok = false := by
    unfold FinishResult at result
    split at result
    · rename_i valid
      exact False.elim (valid.2.2.elim (fun h => by cases h) wrong)
    exact result.1
  rw [failed]
  simp only [Bool.false_eq_true,ite_false]
  icases rest with ⟨state,items,fail⟩
  iapply HΦ
  iframe

end
end Perennial
