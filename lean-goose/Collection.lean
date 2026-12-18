import CachedSignature
import PendingSign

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

-- Keep the bound message and the two rosters together until the last
-- submission. The signing callback is gone and the cache is empty.
def collecting (l r : Loc) (st : round) (m : List w8) (keys : List RosterKey)
    (ws : List curve.scalar) (ns : List curve.PublicNonce) (pair : curve.PublicNonce)
    (own : ShareBytes) (received xs : List ShareBytes) : IProp GF :=
  iprop(l ↦ Session.mk r ∗ r ↦ st ∗ st.group'.keys' ↦*□ keys ∗
    st.group'.weights' ↦*□ ws ∗ st.nonces' ↦* ns ∗ st.shares' ↦* xs ∗
    st.group'.message' ↦* m ∗
    ⌜NonceRoster st.index' st.shares'.len st.shares'.len pair ns ∧
      ShareRoster st.index' st.numShares' st.shares'.len own received xs ∧
      ns.length = keys.length ∧ st.finish' = func.nil ∧ st.final' = Loc.null⌝)

theorem wp_start_collection (l r : Loc) (state : round) (msg : List w8) (len : msg.length = 32)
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
      ∃ (z : GoArray w8 66) (ok : Bool), ⌜FinishResult sp state.group' state.index' early
        original msg key own ns w d k1 k2 z ok⌝ ∗
      if ok then ∃ bound : GoSlice,
        collecting l r
          {consumed state with group' := {state.group' with message' := bound}, numShares' := W64 1}
          msg keys ws ns own z [] (shares.set (sint.nat state.index') z) ∗
        p ↦ PartialSignature.mk z ∗ ⌜err = interface.nil⌝
      else l ↦ Session.mk r ∗ r ↦ consumed state ∗ state.nonces' ↦* ns ∗
        state.group'.keys' ↦*□ keys ∗ state.group'.weights' ↦*□ ws ∗
        state.shares' ↦* shares ∗ parseFailure p err (go!"partial signing failed") }} := by
  intro shares
  wp_start_folded as ⟨#keys,#weights,pending⟩
  ihave %dims := ownSlice_len _ _ _ $$ keys
  wp_apply wp_sign_pending l r state msg len ns sp early original key own keys d k1 k2
    ws w weight canonical full $$ [$keys $weights $pending]
    as %p %err ⟨session,pairs,_,_,%facts,%z,%ok,%result,rest⟩
  · iexact Hpkg2
  iapply HΦ
  iexists z,ok
  isplit
  · ipureintro
    exact result
  cases ok
  · simp only [Bool.false_eq_true,ite_false]
    iframe
    iexact rest
  simp only [ite_true]
  icases rest with ⟨%bound,state,items,msg,ptr,%success⟩
  iexists bound
  iunfold collecting
  iframe
  obtain ⟨nonces,count,empty⟩ := facts
  isplit
  · ipureintro
    exact ⟨nonces,success.2,count.trans dims.1.symm,rfl,empty⟩
  ipureintro
  exact success.1

open github_com.roasbeef.libp521.internal.curve (PublicNonce field scalar)
open github_com.roasbeef.libp521.schnorr (Signature)
open P521 P521.Spec
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]

-- An intermediate submission restores the resource for the next call.
-- The last call exposes the full roster and the result consumed by
-- terminal_collection, even if a peer submitted an invalid response.
omit [DecidableEq PublicNonce] in
theorem wp_submit_collection (l r ptr : Loc) (st : round) (z : ShareBytes)
    (room : st.numShares' ≠ st.shares'.len)
    (m : List w8) (keys : List (GoArray w8 66)) (ws : List scalar) (ns : List PublicNonce)
    (xs received : List ShareBytes) (own : ShareBytes) (pair : PublicNonce)
    (kw : ∀ k ∈ keys, k.arr.length = 66)
    (weights : ∀ w ∈ ws, CanonicalScalar w) (count : ws.length = keys.length)
    (tweakOk : CanonicalScalar st.group'.tweak')
    (sp : Spec.Profile) (hid : transcriptBytes st.group'.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) st.group'.suite'.expand' sp.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) st.group'.suite'.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (convert132 : SliceArraySpec (GF := GF) 132) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      curveReady ∗ ptr ↦ PartialSignature.mk z ∗
      collecting l r st m keys ws ns pair own received xs }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"CombineSig")) (Val #ptr))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
      ptr ↦ PartialSignature.mk z ∗
      if (collected st).numShares' = st.shares'.len then
        l ↦ Session.mk r ∗ st.group'.keys' ↦*□ keys ∗ st.group'.weights' ↦*□ ws ∗
        st.nonces' ↦* ns ∗ st.shares' ↦* submitted st xs z ∗ st.group'.message' ↦* m ∗
        ⌜NonceRoster st.index' st.shares'.len st.shares'.len pair ns ∧
          ShareRoster st.index' st.shares'.len st.shares'.len own (received ++ [z])
            (submitted st xs z) ∧ ns.length = keys.length ∧
          st.finish' = func.nil ∧ st.final' = Loc.null⌝ ∗
        collectionResult r st sp m keys ws ns (submitted st xs z) done err
      else collecting l r (collected st) m keys ws ns pair own (received ++ [z])
        (submitted st xs z) ∗ ⌜done = false ∧ err = interface.nil⌝ }} := by
  wp_start_folded as ⟨#ready,share,round⟩
  iunfold collecting at round
  icases round with ⟨session,state,#keys,#weights,pairs,items,msg,%facts⟩
  obtain ⟨nonces,roster,size,used,empty⟩ := facts
  wp_apply wp_collect_roster l r ptr st z room m keys ws ns xs received own pair
    nonces roster kw weights count tweakOk sp hid primitive expand32 convert32 convert66 convert132
    $$ [$ready $session $state $share $keys $weights $pairs $items $msg]
    as %done %err ⟨session,share,_,_,pairs,items,msg,%next,result⟩
  iapply HΦ
  iframe
  by_cases full : (collected st).numShares' = st.shares'.len
  · rw [ite_eq_left full]
    rw [full] at next
    iframe
    ipureintro
    exact ⟨nonces,next,size,used,empty⟩
  have bounds := next.bounds
  have lt : sint.Z (collected st).numShares' < sint.Z st.shares'.len := by word
  rw [ite_eq_right full]
  rw [collectionResult,ite_eq_left lt]
  icases result with ⟨state,%flags⟩
  iunfold collecting
  iframe
  isplit
  · ipureintro
    exact ⟨nonces,next,size,used,empty⟩
  ipureintro
  exact flags

end
end Perennial
