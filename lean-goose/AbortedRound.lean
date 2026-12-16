import SessionCalls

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

-- A premature attempt leaves the public slots usable. The callback
-- is gone, so completing the roster cannot produce a local share.
def aborted (l r : Loc) (st : round) (own : PublicNonce) (ns : List PublicNonce) : IProp GF :=
  iprop(l ↦ Session.mk r ∗ r ↦ st ∗ st.nonces' ↦* ns ∗
    ⌜NonceRoster st.index' st.numNonces' st.nonces'.len own ns ∧
      st.finish' = func.nil ∧ st.numShares' = W64 0 ∧ st.final' = Loc.null⌝)

-- A copied handle points to the same round. Changing which handle
-- owns the invariant does not change the nonce slots or the callback.
omit package_sem in
theorem abort_alias (l other r : Loc) (st : round) (own : PublicNonce) (ns : List PublicNonce) :
    aborted (GF := GF) l r st own ns ∗ other ↦ Session.mk r ⊢
      aborted other r st own ns ∗ l ↦ Session.mk r := by
  unfold aborted
  iintro ⟨⟨session,state,pairs,facts⟩,copyPtr⟩
  iframe

variable [DecidableEq PublicNonce] in
theorem wp_abort_incomplete (x : SessionSource) (l r : Loc) (st : round)
    (ns : List PublicNonce) (msg : GoArray w8 32) (missing : st.numNonces' ≠ st.nonces'.len) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      pendingRound l r st ns shake x.early x.original x.key x.pair x.keys x.secret
        (x.nonce "1") (x.nonce "2") }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #msg))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      aborted l r (consumed st) x.pair ns ∗ parseFailure p err (go!"incomplete nonce set") }} := by
  wp_start_folded as pending
  iunfold pendingRound at pending
  icases pending with ⟨session,state,pairs,-,-,-,%facts⟩
  obtain ⟨roster,live,_,empty,noSig,_⟩ := facts
  wp_apply wp_sign_incomplete l r st msg live missing
    $$ [$session $state] as %p %err ⟨session,state,fail⟩
  iapply HΦ
  iunfold aborted
  iframe
  ipureintro
  exact ⟨roster,rfl,empty,noSig⟩

theorem wp_abort_retry (l r : Loc) (st : round) (own : PublicNonce)
    (ns : List PublicNonce) (msg : GoArray w8 32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      aborted l r st own ns }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #msg))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      aborted l r st own ns ∗ parseFailure p err (go!"nonce pair already consumed") }} := by
  wp_start_folded as stopped
  iunfold aborted at stopped
  icases stopped with ⟨session,state,pairs,%facts⟩
  wp_apply wp_sign_consumed l r st msg facts.2.1
    $$ [$session $state] as %p %err ⟨session,state,fail⟩
  have same : consumed st = st := by unfold consumed; rw [← facts.2.1]
  rw [same]
  iapply HΦ
  iunfold aborted
  iframe
  ipureintro
  exact facts

-- A peer response cannot start collection without a local share.
theorem wp_abort_submit (l r ptr : Loc) (st : round) (own : PublicNonce)
    (ns : List PublicNonce) (nonnull : ptr ≠ Loc.null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      aborted l r st own ns }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"CombineSig")) (Val #ptr))
    {{ (err : GoInterface), RET (PairV #false #err);
      aborted l r st own ns ∗ parseFailure Loc.null err (go!"unexpected partial signature") }} := by
  wp_start_folded as stopped
  iunfold aborted at stopped
  icases stopped with ⟨session,state,pairs,%facts⟩
  wp_apply wp_combineSig_closed l r ptr st nonnull (Or.inl facts.2.2.1)
    $$ [$session $state] as %err ⟨session,state,fail⟩
  iapply HΦ
  iunfold aborted
  iframe
  ipureintro
  exact facts

theorem wp_abort_final (l r : Loc) (st : round) (own : PublicNonce) (ns : List PublicNonce) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      aborted l r st own ns }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"FinalSig")) (Val #()))
    {{ RET #Loc.null; aborted l r st own ns }} := by
  wp_start_folded as stopped
  iunfold aborted at stopped
  icases stopped with ⟨session,state,pairs,%facts⟩
  wp_apply wp_final_sig l r st $$ [$session $state] as ⟨session,state⟩
  rw [facts.2.2.2]
  iapply HΦ
  iunfold aborted
  iframe
  ipureintro
  exact facts

-- A retry through a copy during collection leaves the signed
-- transcript available for the next CombineSig call.
variable [DecidableEq PublicNonce] in
theorem wp_signed_retry (x : SessionSource) (l other r : Loc) (st : round)
    (m : List w8) (ns : List PublicNonce) (own : ShareBytes)
    (received xs : List ShareBytes) (msg : GoArray w8 32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      other ↦ Session.mk r ∗ signedCollection x l r st m ns own received xs }}
      (App (Val (other @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #msg))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      other ↦ Session.mk r ∗ signedCollection x l r st m ns own received xs ∗
      parseFailure p err (go!"nonce pair already consumed") }} := by
  wp_start_folded as ⟨copyPtr,round⟩
  iunfold signedCollection at round
  icases round with ⟨collect,source⟩
  iunfold collecting at collect
  icases collect with ⟨session,state,ks,ws,pairs,items,msg,%facts⟩
  have used := facts.2.2.2.1
  wp_apply wp_sign_consumed other r st msg used
    $$ [$copyPtr $state] as %p %err ⟨copyPtr,state,fail⟩
  have same : consumed st = st := by unfold consumed; rw [← used]
  rw [same]
  iapply HΦ
  iunfold signedCollection
  iunfold collecting
  iframe
  ipureintro
  exact facts

local notation "nonceTy" => go.SliceType PublicNonce.ty
variable [DecidableEq PublicNonce] [go.IsStrictlyComparable PublicNonce.ty PublicNonce]
variable [go.IsStrictlyComparable field.ty field]
variable [FuncUnfold slices.Index' [nonceTy,PublicNonce.ty] (slices.Index.impl nonceTy PublicNonce.ty)]
variable [FuncUnfold slices.Contains [nonceTy,PublicNonce.ty] (slices.Contains.impl nonceTy PublicNonce.ty)]

-- Late registration only changes the public nonce slots and count.
theorem wp_abort_register (l r : Loc) (state : round) (ns : List PublicNonce)
    (own : PublicNonce)
    (xs ys : List w8) (hx : xs.length = 66) (hy : ys.length = 66)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    let pair := PublicNonce.mk (array.mk 66 xs) (array.mk 66 ys)
    let pending := fun st pairs => aborted (GF := GF) l r st own pairs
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
  unfold pending aborted
  wp_start_folded as ⟨session,state,pairs,%facts⟩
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
