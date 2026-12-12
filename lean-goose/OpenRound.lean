import ContextRoster

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2
open github_com.roasbeef.libp521.internal.curve (PublicNonce scalar field)
open P521 P521.Spec

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [DecidableEq PublicNonce]

-- Registration only writes the nonce list and its count. Keep the
-- callback, empty response slots and original message together.
def pendingRound (l r : Loc) (st : round) (ns : List PublicNonce)
    (sp : Spec.Profile) (early : Bool) (m : List w8)
    (pk : RosterKey) (own : PublicNonce) (ks : List RosterKey) (d k1 k2 : Nat) : IProp GF :=
  iprop(l ↦ Session.mk r ∗ r ↦ st ∗ st.nonces' ↦* ns ∗
    st.shares' ↦* List.replicate ns.length (zero_val ShareBytes) ∗
    st.group'.message' ↦* m ∗
    NonceCalls st.finish' sp st.group' st.index' early m pk own ks DFrac.discard d k1 k2 ∗
    ⌜NonceRoster st.index' st.numNonces' st.nonces'.len own ns ∧
      st.finish' ≠ func.nil ∧ st.shares'.len = st.nonces'.len ∧
      st.numShares' = W64 0 ∧ st.final' = Loc.null ∧ ns.length = ks.length⌝)

omit [GooseSemantics] [GooseInterp] go_gctx sem [DecidableEq PublicNonce] in
theorem signer_weight (c : Context) (ks : List RosterKey) (ws : List scalar)
    (pk : RosterKey) (matched : matchedSigner c ks pk) (same : ws.length = ks.length)
    (canonical : ∀ w ∈ ws, CanonicalScalar w) :
    ∃ w, ws[sint.nat c.index']? = some w ∧ CanonicalScalar w := by
  have slot := matched.2.2.2.1
  have pos := (List.getElem?_eq_some_iff.mp slot).choose
  have bound : sint.nat c.index' < ws.length := by rw [same]; exact pos
  exact ⟨_,List.getElem?_eq_getElem bound,canonical _ (List.getElem_mem bound)⟩

theorem new_round_roster (c : Context) (ks : List RosterKey) (o : sessionOptions)
    (m fresh : List w8) (sp : Spec.Profile) (l : Loc) :
    newRound (GF := GF) c ks DFrac.discard o m fresh sp l interface.nil ⊢
      ∃ (r : Loc) (st : round) (ns : List PublicNonce) (pk : RosterKey) (own : PublicNonce),
        let early := decide (o.msg' = Loc.null)
        let d := c.key'.key'.arr
        let fields := [fresh,d,pk.arr,c.group'.list'.arr,c.group'.pk'.arr]
        let k := fun j => if early then Spec.hash sp ("musig/pre/nonce" ++ j) (fields.map transcriptBytes)
          else Spec.hash sp ("musig/nonce" ++ j) ((fields ++ [m]).map transcriptBytes)
        iprop(pendingRound l r st ns sp early m pk own ks (wideValue d) (k "1") (k "2") ∗
          ⌜d.length = 66 ∧ fresh.length = 32 ∧ matchedSigner c ks pk ∧ st.index' = c.index' ∧ st.numNonces' = W64 1 ∧
            st.group' = {c.group' with message' := st.group'.message'} ∧
            NonceOutput (k "1") (k "2") own st.finish' true⌝) := by
  iintro h
  iunfold newRound at h
  icases h with (⟨-,fail⟩ | ⟨%pk,%bound,%own,%finish,%ok,%facts,rest⟩)
  · iunfold parseFailure at fail
    icases fail with ⟨%e,%bad,-⟩
    cases bad.2
  cases ok
  · simp only [Bool.false_eq_true,ite_false] at *
    iunfold parseFailure at rest
    icases rest with ⟨%e,%bad,-⟩
    cases bad.2
  simp only [ite_true] at *
  icases rest with ⟨%r,%ns,%shares,session,state,pairs,items,msg,calls,%lengths⟩
  ihave %nl := ownSlice_len _ _ _ $$ pairs
  ihave %sl := ownSlice_len _ _ _ $$ items
  simp only [List.length_set,List.length_replicate] at nl sl
  have initial := roster_from_session c ks pk facts.1 _ _ finish own facts.2 ns nl.1
  let st := round.mk {c.group' with message' := bound} c.index' finish ns shares (W64 1) 0 Loc.null
  let xs := (List.replicate ks.length (zero_val PublicNonce)).set (sint.Z c.index').toNat own
  iexists r,st,xs,pk,own
  iunfold pendingRound
  simp only [st,xs,List.length_set,List.length_replicate]
  iframe
  ipureintro
  exact ⟨⟨initial.1,initial.2,by word,by trivial,by trivial,by trivial⟩,
    lengths.2.1,lengths.2.2,facts.1,by trivial,by trivial,by trivial,facts.2⟩

end
end Perennial
