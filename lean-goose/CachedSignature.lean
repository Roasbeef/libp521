import CollectRoster
import CheckedRound
import RowModel

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2

set_option maxHeartbeats 12000000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]


open github_com.roasbeef.libp521.internal.curve (PublicNonce field scalar)
open github_com.roasbeef.libp521.schnorr (Signature)
open P521 P521.Spec
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

-- Batch.prepare_rejects proves this in lean/BatchInput.lean. The
-- projective verifier reconstructs the nonce while ParseSignature
-- independently checks the lift of its packed encoding.
def PreparationSound : Prop :=
  ∀ (sp : Spec.Profile) (pk m r s : Bytes),
    ¬(num s < n ∧ Batch.liftable pk ∧ Batch.liftable r) → ¬Triple.accepts sp pk m r s

-- Successful verification implies both signature parser checks.
omit [GooseSemantics] [GooseInterp] go_gctx sem package_sem in
theorem combine_canonical (rejects : PreparationSound)
    (sp : Spec.Profile) (g : github_com.roasbeef.libp521.internal.curve.SigningGroup)
    (m : List w8) (keys : List RosterKey) (ws : List scalar) (ns : List PublicNonce)
    (xs : List ShareBytes) (sig : GoArray w8 132)
    (h : CombineResult sp g m keys ws ns xs sig true) :
    Triple.accepts sp (transcriptBytes g.pk'.arr) (transcriptBytes m)
      (transcriptBytes (sig.arr.take 66)) (transcriptBytes (sig.arr.drop 66)) ∧
    (PackedValid (sig.arr.take 66) ∧ wideValue (sig.arr.drop 66) < n) := by
  obtain ⟨t,live,_,_,_,wire,accept⟩ := combined_tweaked_signature sp g m keys ws ns xs sig h
  have width := (round_canonical live).2.2
  have parts := split_candidate sig.arr _ _ (by simp [transcriptBytes,width]) wire
  rw [← parts.1,← parts.2] at accept
  have lifts : Batch.liftable (transcriptBytes (sig.arr.take 66)) :=
    Classical.byContradiction fun bad => rejects _ _ _ _ _ (fun h => bad h.2.2) accept
  refine ⟨accept,?_,accept.2.1⟩
  unfold Batch.liftable transcriptBytes at lifts
  unfold PackedValid rootValue rhsValue wideValue
  dsimp only at lifts ⊢
  exact ⟨lifts.1,lifts.2.2⟩

-- A terminal submission either records a verified signature or
-- leaves the cache unchanged and returns the combination error.
omit package_sem in
theorem terminal_collection (rejects : PreparationSound) (r : Loc) (st : round) (sp : Spec.Profile) (m : List w8)
    (keys : List RosterKey) (ws : List scalar) (ns : List PublicNonce)
    (xs : List ShareBytes) (done : Bool) (err : GoInterface)
    (full : (collected st).numShares' = st.shares'.len) :
    collectionResult (GF := GF) r st sp m keys ws ns xs done err ⊢
      (r ↦ collected st ∗ ⌜done = false⌝ ∗ parseFailure Loc.null err (go!"invalid partial signatures") ∗
        ⌜∃ sig, CombineResult sp st.group' m keys ws ns xs sig false⌝) ∨
      (∃ (final : Loc) (sig : GoArray w8 132),
        r ↦ {(collected st) with final' := final} ∗ final ↦ Signature.mk sig ∗
        ⌜done = true ∧ err = interface.nil ∧ CombineResult sp st.group' m keys ws ns xs sig true ∧
          Triple.accepts sp (transcriptBytes st.group'.pk'.arr) (transcriptBytes m)
            (transcriptBytes (sig.arr.take 66)) (transcriptBytes (sig.arr.drop 66))⌝) := by
  rw [collectionResult,ite_eq_right (show ¬ sint.Z (collected st).numShares' <
    sint.Z st.shares'.len by rw [full]; omega)]
  iintro ⟨%sig,%ok,%check,rest⟩
  cases ok
  · simp only [Bool.false_eq_true,ite_false]
    icases rest with ⟨state,%flag,fail⟩
    ileft
    iframe
    ipureintro
    exact ⟨flag,sig,check⟩
  · have canonical := combine_canonical rejects _ _ _ _ _ _ _ _ check
    have len : sig.arr.length = 132 := by
      obtain ⟨t,live,_,_,_,wire,_⟩ := combined_tweaked_signature _ _ _ _ _ _ _ _ check
      have width := (round_canonical live).2.2
      have size := congrArg Array.size wire
      simpa [transcriptBytes,width,be] using size
    have back := (compactBytes_spec len canonical.2.1.1 canonical.2.2).2
    simp only [back,ite_true,ite_eq_left canonical.2]
    icases rest with ⟨%final,state,stored,%success⟩
    iright
    iexists final,sig
    iframe
    ipureintro
    exact ⟨success.1,success.2,check,canonical.1⟩

-- Retain the link from the successful Group postcondition through
-- the actual cached bytes. The reader sees the same pointer and the
-- same response sum as the successful terminal submission.
theorem wp_final_checked (l r : Loc) (st : round) (sig : GoArray w8 132)
    (sp : Spec.Profile) (m : List w8) (keys : List RosterKey) (ws : List scalar)
    (ns : List PublicNonce) (xs : List ShareBytes)
    (group : ∃ q, rosterSum sp (rosterHash sp keys) keys keys.length = some q ∧
      q.z ≠ 0 ∧ transcriptBytes st.group'.pk'.arr = pack ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩ ∧
      weightsMatch sp (rosterHash sp keys) keys ws keys.length)
    (plain : st.group'.tweak' = zero_val scalar)
    (result : CombineResult sp st.group' m keys ws ns xs sig true) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      l ↦ Session.mk r ∗ r ↦ st ∗ st.final' ↦ Signature.mk sig }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"FinalSig")) (Val #()))
    {{ RET #st.final'; l ↦ Session.mk r ∗ r ↦ st ∗ st.final' ↦ Signature.mk sig ∗
      ⌜st.final' ≠ Loc.null ∧
        ∃ rx b e, transcriptBytes sig.arr = rx ++ be 66 (sharesTotal xs) ∧
          Triple.accepts sp (transcriptBytes st.group'.pk'.arr) (transcriptBytes m)
            rx (be 66 (sharesTotal xs)) ∧
          Triple.checkedRound sp (transcriptBytes st.group'.pk'.arr) (transcriptBytes m) rx
            ((List.range keys.length).map (signerAt keys ws ns xs)) b e (sharesTotal xs)⌝ }} := by
  wp_start_folded as ⟨session,state,stored⟩
  ihave %nonnull := typedPointsto_not_null _ _ _ $$ stored
  wp_apply wp_final_sig l r st $$ [$session $state] as ⟨session,state⟩
  iapply HΦ
  iframe
  ipureintro
  obtain ⟨q,agg,finite,pk,weights⟩ := group
  obtain ⟨t,live,count,size,checked,wire,accept⟩ := combined_signature _ _ _ _ _ _ _ _ plain result
  exact ⟨nonnull,_,_,_,wire,accept,
    checked_round _ _ _ _ _ _ _ _ _ agg finite pk weights count size live checked⟩

end
end Perennial
