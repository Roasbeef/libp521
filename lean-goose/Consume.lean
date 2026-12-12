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

-- Copies of Session share a pointer to the round. Clearing the finish
-- field prevents all copies from signing again, including after errors.
def consumed (state : round) : round := {state with finish' := func.nil}

theorem wp_sign_consumed (l r : Loc) (state : round) (msg : GoArray w8 32)
    (used : state.finish' = func.nil) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      l ↦ Session.mk r ∗ r ↦ state }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #msg))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      l ↦ Session.mk r ∗ r ↦ consumed state ∗ parseFailure p err (go!"nonce pair already consumed") }} := by
  wp_start as ⟨session,state⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ session
  ihave %hr := typedPointsto_not_null _ _ _ $$ state
  iStructNamed session
  iStructNamed state
  wp_auto
  rw [decide_eq_true used]
  wp_auto
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  isplitl [round]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  isplitr [ptr msg]
  · iapply typedPointsto_combine _ _ _ hr
    simp only [TypedPointsto.typedPointstoDef,consumed]
    iframe
  iunfold parseFailure
  iexists err
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

theorem wp_sign_incomplete (l r : Loc) (state : round) (msg : GoArray w8 32)
    (live : state.finish' ≠ func.nil) (missing : state.numNonces' ≠ state.nonces'.len) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      l ↦ Session.mk r ∗ r ↦ state }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #msg))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      l ↦ Session.mk r ∗ r ↦ consumed state ∗ parseFailure p err (go!"incomplete nonce set") }} := by
  wp_start as ⟨session,state⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ session
  ihave %hr := typedPointsto_not_null _ _ _ $$ state
  iStructNamed session
  iStructNamed state
  wp_auto
  rw [decide_eq_false live]
  wp_auto
  rw [decide_eq_false missing]
  wp_auto
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  isplitl [round]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  isplitr [ptr msg]
  · iapply typedPointsto_combine _ _ _ hr
    simp only [TypedPointsto.typedPointstoDef,consumed]
    iframe
  iunfold parseFailure
  iexists err
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

-- This is a single-use resource. Proving that Start supplies it for
-- the correct response and nonce roster is a separate obligation.
-- Both callback outcomes return the input list for later combination.
def FinishOnce (state : round)
    (ns : List github_com.roasbeef.libp521.internal.curve.PublicNonce)
    (msg : List w8) (z : GoArray w8 66) (ok : Bool) : IProp GF :=
  iprop(∀ (buf : GoSlice) (Φ : val → IProp GF),
    state.nonces' ↦* ns -∗ buf ↦* msg -∗
    ▷ (state.nonces' ↦* ns -∗ buf ↦* msg -∗ Φ (PairV #z #ok)) -∗
      WP (App (App (Val #state.finish') (Val #state.nonces')) (Val #buf)) {{ Φ }})

-- A concrete callback determines its output while it runs. Keep
-- that relation in the public postcondition, including on failure.
def FinishRelation (state : round)
    (ns : List github_com.roasbeef.libp521.internal.curve.PublicNonce)
    (msg : List w8) (R : GoArray w8 66 → Bool → Prop) : IProp GF :=
  iprop(∀ (buf : GoSlice) (Φ : val → IProp GF),
    state.nonces' ↦* ns -∗ buf ↦* msg -∗
    ▷ (∀ (z : GoArray w8 66) (ok : Bool), state.nonces' ↦* ns -∗ buf ↦* msg -∗
      ⌜R z ok⌝ -∗ Φ (PairV #z #ok)) -∗
      WP (App (App (Val #state.finish') (Val #state.nonces')) (Val #buf)) {{ Φ }})

theorem wp_sign_relation (l r : Loc) (state : round) (msg : List w8) (len : msg.length = 32)
    (ns : List github_com.roasbeef.libp521.internal.curve.PublicNonce)
    (shares : List (GoArray w8 66)) (R : GoArray w8 66 → Bool → Prop)
    (live : state.finish' ≠ func.nil) (full : state.numNonces' = state.nonces'.len)
    (index : 0 ≤ sint.Z state.index' ∧ sint.Z state.index' < shares.length) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      l ↦ Session.mk r ∗ r ↦ state ∗ state.shares' ↦* shares ∗
      state.nonces' ↦* ns ∗ FinishRelation state ns msg R }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #(array.mk 32 msg)))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      l ↦ Session.mk r ∗ state.nonces' ↦* ns ∗
      ∃ (z : GoArray w8 66) (ok : Bool), ⌜R z ok⌝ ∗
      if ok then ∃ bound : GoSlice,
        r ↦ {consumed state with group' := {state.group' with message' := bound}, numShares' := W64 1} ∗
        state.shares' ↦* shares.set (sint.Z state.index').toNat z ∗ bound ↦* msg ∗
        p ↦ PartialSignature.mk z ∗ ⌜err = interface.nil⌝
      else r ↦ consumed state ∗ state.shares' ↦* shares ∗ parseFailure p err (go!"partial signing failed") }} := by
  wp_start as ⟨session,state,roster,pairs,callback⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ session
  ihave %hr := typedPointsto_not_null _ _ _ $$ state
  iStructNamed session
  iStructNamed state
  wp_auto
  rw [decide_eq_false live]
  wp_auto
  rw [decide_eq_true full]
  wp_auto
  ihave src := slice_array msg_ptr 32 (array.mk 32 msg) (by simp [len]) $$ msg
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 32-W64 0 = W64 32 by rfl]
  -- Pass the sole use of the signing callback to the call. Neither
  -- branch receives that permission back.
  wp_bind (App (App (Val #state.finish') (Val #state.nonces')) _)
  iunfold FinishRelation at callback
  iapply callback $$ pairs src
  imodintro
  iintro %z %ok pairs src %result
  cases ok
  · wp_auto
    wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe pairs
    isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iexists z, false
    simp only [Bool.false_eq_true,ite_false]
    isplitr
    · ipureintro; exact result
    iframe
    isplitr [ptr msg]
    · iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef,consumed]
      iframe
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  · wp_auto
    rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 32-W64 0 = W64 32 by rfl]
    wp_method_call
    wp_auto
    wp_apply wp_bind_message _ _ msg (DFrac.own 1) $$ [$src] as %bound ⟨-,bytes,-⟩
    ihave %size := ownSlice_len _ _ _ $$ roster
    have eq : shares.length = (sint.Z state.shares'.len).toNat := size.1
    rw [ite_eq_left (show 0 ≤ sint.Z state.index' ∧
      sint.Z state.index' < sint.Z state.shares'.len by omega)]
    wp_apply wp_store_slice_index state.shares' _ shares z $$ [roster] as roster
    · iframe
      ipureintro
      exact index
    iapply HΦ
    isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iframe pairs
    iexists z,true
    simp only [ite_true]
    isplitr
    · ipureintro; exact result
    iexists bound
    iframe
    iapply typedPointsto_combine _ _ _ hr
    simp only [TypedPointsto.typedPointstoDef,consumed]
    iframe

-- The original fixed-result interface is a special case.
theorem wp_sign_ready (l r : Loc) (state : round) (msg : List w8) (len : msg.length = 32)
    (ns : List github_com.roasbeef.libp521.internal.curve.PublicNonce)
    (shares : List (GoArray w8 66)) (z : GoArray w8 66) (ok : Bool)
    (live : state.finish' ≠ func.nil) (full : state.numNonces' = state.nonces'.len)
    (index : 0 ≤ sint.Z state.index' ∧ sint.Z state.index' < shares.length) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      l ↦ Session.mk r ∗ r ↦ state ∗ state.shares' ↦* shares ∗
      state.nonces' ↦* ns ∗ FinishOnce state ns msg z ok }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #(array.mk 32 msg)))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      l ↦ Session.mk r ∗ state.nonces' ↦* ns ∗
      if ok then ∃ bound : GoSlice,
        r ↦ {consumed state with group' := {state.group' with message' := bound}, numShares' := W64 1} ∗
        state.shares' ↦* shares.set (sint.Z state.index').toNat z ∗ bound ↦* msg ∗
        p ↦ PartialSignature.mk z ∗ ⌜err = interface.nil⌝
      else r ↦ consumed state ∗ state.shares' ↦* shares ∗ parseFailure p err (go!"partial signing failed") }} := by
  wp_start_folded as ⟨session,state,roster,pairs,callback⟩
  let R := fun (x : GoArray w8 66) (b : Bool) => x = z ∧ b = ok
  wp_apply wp_sign_relation l r state msg len ns shares R live full index
    $$ [$session $state $roster $pairs callback] as %p %err ⟨session,pairs,%x,%b,%same,result⟩
  · iunfold FinishRelation
    iintro %buf %post pairs src next
    iunfold FinishOnce at callback
    iapply callback $$ pairs src
    imodintro
    iintro pairs src
    iapply next $$ pairs src
    ipureintro
    exact ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := same
  iapply HΦ
  iframe

end
end Perennial
