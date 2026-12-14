import OpenRound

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

-- Unpack the registration invariant at the last nonce. Return the
-- corresponding nonce positions alongside the response slots so the
-- caller can use the same signer order for collection.
theorem wp_sign_pending (l r : Loc) (state : round) (msg : List w8) (len : msg.length = 32)
    (ns : List github_com.roasbeef.libp521.internal.curve.PublicNonce)
    (sp : P521.Spec.Profile) (early : Bool) (original : List w8)
    (key : GoArray w8 66) (own : curve.PublicNonce) (keys : List (GoArray w8 66))
    (d k1 k2 : Nat) (ws : List curve.scalar) (w : curve.scalar)
    (weight : ws[sint.nat state.index']? = some w) (canonical : CanonicalScalar w)
    (full : state.numNonces' = state.nonces'.len) :
    let shares := List.replicate ns.length (zero_val ShareBytes)
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      state.group'.keys' ↦*□ keys ∗ state.group'.weights' ↦*□ ws ∗
      pendingRound l r state ns sp early original key own keys d k1 k2 }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #(array.mk 32 msg)))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      l ↦ Session.mk r ∗ state.nonces' ↦* ns ∗
      state.group'.keys' ↦*□ keys ∗ state.group'.weights' ↦*□ ws ∗
      ⌜NonceRoster state.index' state.shares'.len state.shares'.len own ns ∧ ns.length = sint.nat state.group'.keys'.len ∧
        state.final' = Loc.null⌝ ∗
      ∃ (z : GoArray w8 66) (ok : Bool), ⌜FinishResult sp state.group' state.index' early
        original msg key own ns w d k1 k2 z ok⌝ ∗
      if ok then ∃ bound : GoSlice,
        r ↦ {consumed state with group' := {state.group' with message' := bound}, numShares' := W64 1} ∗
        state.shares' ↦* shares.set (sint.Z state.index').toNat z ∗ bound ↦* msg ∗
        p ↦ PartialSignature.mk z ∗ ⌜err = interface.nil ∧
          ShareRoster state.index' (W64 1) state.shares'.len z []
            (shares.set (sint.nat state.index') z)⌝
      else r ↦ consumed state ∗ state.shares' ↦* shares ∗ parseFailure p err (go!"partial signing failed") }} := by
  intro shares
  wp_start_folded as ⟨#keys,#weights,pending⟩
  iunfold pendingRound at pending
  icases pending with ⟨session,state,pairs,items,msg,calls,%facts⟩
  ihave %dims := ownSlice_len _ _ _ $$ keys
  obtain ⟨roster,live,size,_,empty,count⟩ := facts
  rw [full] at roster
  wp_apply wp_sign_roster l r state msg len ns sp early original key own keys d k1 k2
    ws w weight canonical roster live full size
    $$ [$session $state $items $pairs $keys $weights $msg $calls]
    as %p %err ⟨session,pairs,ks,ws,result⟩
  · iexact Hpkg2
  iapply HΦ
  iframe
  ipureintro
  rw [size]
  exact ⟨roster,count.trans dims.1,empty⟩

end
end Perennial
