import Consume
import NonceGen
import ParseKeys
import BindMessage
import SessionRead

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

open github_com.roasbeef.libp521.internal
variable [DecidableEq curve.PublicNonce]

-- The callback relation comes directly from the function returned
-- by SigningGroup.Start. The caller supplies the matching state and
-- weight, without predicting either the share or the success flag.
theorem wp_sign_from_start (l r : Loc) (state : round) (msg : List w8) (len : msg.length = 32)
    (ns : List github_com.roasbeef.libp521.internal.curve.PublicNonce)
    (shares : List (GoArray w8 66))
    (sp : P521.Spec.Profile) (early : Bool) (original : List w8)
    (key : GoArray w8 66) (own : curve.PublicNonce) (keys : List (GoArray w8 66))
    (dq : DFrac) (d k1 k2 : Nat) (ws : List curve.scalar) (w : curve.scalar)
    (weight : ws[sint.nat state.index']? = some w) (canonical : CanonicalScalar w)
    (width : ∀ pair ∈ ns, pair.First'.arr.length = 66 ∧ pair.Second'.arr.length = 66)
    (live : state.finish' ≠ func.nil) (full : state.numNonces' = state.nonces'.len)
    (index : 0 ≤ sint.Z state.index' ∧ sint.Z state.index' < shares.length) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      l ↦ Session.mk r ∗ r ↦ state ∗ state.shares' ↦* shares ∗
      state.nonces' ↦* ns ∗ state.group'.keys' ↦*{dq} keys ∗
      state.group'.weights' ↦*{dq} ws ∗ state.group'.message' ↦* original ∗
      NonceCalls state.finish' sp state.group' state.index' early original key own keys dq d k1 k2 }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #(array.mk 32 msg)))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      l ↦ Session.mk r ∗ state.nonces' ↦* ns ∗
      ∃ (z : GoArray w8 66) (ok : Bool), ⌜FinishResult sp state.group' state.index' early
        original msg key own ns w d k1 k2 z ok⌝ ∗
      if ok then ∃ bound : GoSlice,
        r ↦ {consumed state with group' := {state.group' with message' := bound}, numShares' := W64 1} ∗
        state.shares' ↦* shares.set (sint.Z state.index').toNat z ∗ bound ↦* msg ∗
        p ↦ PartialSignature.mk z ∗ ⌜err = interface.nil⌝
      else r ↦ consumed state ∗ state.shares' ↦* shares ∗ parseFailure p err (go!"partial signing failed") }} := by
  wp_start_folded as ⟨session,state,roster,pairs,keys,weights,original,calls⟩
  let R := FinishResult sp state.group' state.index' early original msg key own ns w d k1 k2
  wp_apply wp_sign_relation l r state msg len ns shares R live full index
    $$ [$session $state $roster $pairs keys weights original calls] as %p %err ⟨session,pairs,result⟩
  · iunfold FinishRelation
    iintro %buf %post pairs src next
    iunfold NonceCalls at calls
    icases calls with ⟨%used,flag,-,first⟩
    ispecialize first $$ %state.nonces' %buf %ns %msg %ws %w %post
    iapply first $$ [] flag keys weights original pairs src
    · ipureintro
      exact ⟨weight,canonical,width⟩
    imodintro
    iintro %z %ok _ pairs src result
    iapply next $$ pairs src result
  iapply HΦ
  iframe

end
end Perennial
