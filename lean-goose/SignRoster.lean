import ShareRoster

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

-- The caller only needs to freeze the group once. Both Sign and
-- CombineSig can read the same keys and coefficients thereafter.
omit package_sem in
theorem freeze_roster (g : curve.SigningGroup) (keys : List (GoArray w8 67))
    (ws : List curve.scalar) :
    (g.keys' ↦* keys ∗ g.weights' ↦* ws : IProp GF) ⊢
      |={⊤}=> g.keys' ↦*□ keys ∗ g.weights' ↦*□ ws := by
  iintro ⟨keys,weights⟩
  ipersist keys
  ipersist weights
  imodintro
  isplitl []
  · iexact keys
  iexact weights

variable [DecidableEq curve.PublicNonce]

-- A full nonce roster fixes the signer's position. The first share
-- takes that slot and leaves every other position available.
theorem wp_sign_roster (l r : Loc) (state : round) (msg : List w8) (len : msg.length = 32)
    (ns : List github_com.roasbeef.libp521.internal.curve.PublicNonce)
    (sp : P521.Spec.Profile) (early : Bool) (original : List w8)
    (key : GoArray w8 67) (own : curve.PublicNonce) (keys : List (GoArray w8 67))
    (d k1 k2 : Nat) (ws : List curve.scalar) (w : curve.scalar)
    (weight : ws[sint.nat state.index']? = some w) (canonical : CanonicalScalar w)
    (roster : NonceRoster state.index' state.nonces'.len state.nonces'.len own ns)
    (live : state.finish' ≠ func.nil) (full : state.numNonces' = state.nonces'.len)
    (size : state.shares'.len = state.nonces'.len) :
    let shares := List.replicate ns.length (zero_val ShareBytes)
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      l ↦ Session.mk r ∗ r ↦ state ∗ state.shares' ↦* shares ∗
      state.nonces' ↦* ns ∗ state.group'.keys' ↦*{DFrac.discard} keys ∗
      state.group'.weights' ↦*{DFrac.discard} ws ∗ state.group'.message' ↦* original ∗
      NonceCalls state.finish' sp state.group' state.index' early original key own keys DFrac.discard d k1 k2 }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #(array.mk 32 msg)))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      l ↦ Session.mk r ∗ state.nonces' ↦* ns ∗
      state.group'.keys' ↦*□ keys ∗ state.group'.weights' ↦*□ ws ∗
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
  have inputs := roster.sign_inputs shares (by simp [shares])
  wp_start_folded as ⟨session,state,items,pairs,#keys,#weights,original,calls⟩
  wp_apply wp_sign_from_start l r state msg len ns shares sp early original key own keys
    DFrac.discard d k1 k2 ws w weight canonical inputs.2.1 live full inputs.1
    $$ [$session $state $items $pairs $keys $weights $original $calls]
    as %p %err ⟨session,pairs,%z,%ok,%result,rest⟩
  · iexact Hpkg2
  iapply HΦ
  iframe
  isplitl []
  · iexact keys
  isplitl []
  · iexact weights
  iexists z,ok
  isplitl []
  · ipureintro
    exact result
  cases ok
  · simp only [Bool.false_eq_true,ite_false] at *
    iexact rest
  · simp only [ite_true] at *
    icases rest with ⟨%bound,state,items,msg,out,%errEq⟩
    ihave %hp := typedPointsto_not_null _ _ _ $$ out
    iStructNamed out
    ihave %width := array_len _ _ _ _ $$ z
    ihave out : (p ↦ PartialSignature.mk z : IProp GF) $$ [z]
    · iapply typedPointsto_combine _ _ _ hp
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iexists bound
    iframe
    ipureintro
    refine ⟨errEq,?_⟩
    rw [size]
    unfold shares
    rw [roster.len]
    exact signed_roster _ _ roster.slot z (by omega)

end
end Perennial
