import SessionWire
import Collection
import ContextRoster

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2
open github_com.roasbeef.libp521.schnorr (Signature)
open github_com.roasbeef.libp521.internal
open curve (PublicNonce SigningGroup field scalar)
open P521 P521.Spec

set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

variable [GooseExts]

-- Freeze the context and the nonce inputs at NewSession. None of
-- these values changes during registration or share collection.
structure SessionSource [GooseExts] where
  ctx : Context
  keys : List RosterKey
  ws : List scalar
  key : RosterKey
  fresh : List w8
  original : List w8
  early : Bool
  pair : PublicNonce
  callback : GoFunc

namespace SessionSource

def nonce (x : SessionSource) (j : String) :=
  let g := x.ctx.group'
  let parts := [x.fresh,x.ctx.key'.key'.arr,x.key.arr,g.list'.arr,g.pk'.arr]
  if x.early then Spec.hash shake ("musig/pre/nonce" ++ j) (parts.map transcriptBytes)
  else Spec.hash shake ("musig/nonce" ++ j) ((parts ++ [x.original]).map transcriptBytes)

def secret (x : SessionSource) := wideValue x.ctx.key'.key'.arr

def initialized (x : SessionSource) :=
  matchedSigner x.ctx x.keys x.key ∧ x.ctx.key'.key'.arr.length = 66 ∧
  x.fresh.length = 32 ∧ NonceOutput (x.nonce "1") (x.nonce "2") x.pair x.callback true

def linked (x : SessionSource) (st : round) :=
  st.index' = x.ctx.index' ∧ st.group' = {x.ctx.group' with message' := st.group'.message'}

def transcript (x : SessionSource) (m : List w8) (ns : List PublicNonce)
    (z : ShareBytes) (zs : List ShareBytes) (sig : GoArray w8 132) :=
  let g := x.ctx.group'
  Triple.sessionTrace shake ⟨x.keys.map keyWire,x.ws.map decodeWords,
    transcriptBytes g.list'.arr,transcriptBytes g.pk'.arr⟩ (sint.nat x.ctx.index')
    (transcriptBytes x.ctx.key'.key'.arr) (transcriptBytes x.fresh)
    (if x.early then none else some (transcriptBytes x.original))
    (transcriptBytes m) (nonceWire x.pair) (transcriptBytes z.arr)
    (ns.map nonceWire) (zs.map fun y => transcriptBytes y.arr) (transcriptBytes sig.arr)

variable [DecidableEq PublicNonce]

def signedResult (x : SessionSource) (m : List w8) (ns : List PublicNonce) (z : ShareBytes) :=
  ∃ (g : SigningGroup) (w : scalar), g.pk' = x.ctx.group'.pk' ∧
    x.ws[sint.nat x.ctx.index']? = some w ∧
    FinishResult shake g x.ctx.index' x.early x.original m x.key x.pair ns w x.secret
      (x.nonce "1") (x.nonce "2") z true

end SessionSource

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]
variable [DecidableEq PublicNonce]

-- Keep the group calculations from context_roster.
def SessionSource.grouped (x : SessionSource) :=
  2 ≤ x.keys.length ∧ distinctKeys x.keys x.keys.length ∧
  x.ctx.group'.tweak' = zero_val scalar ∧
  x.ctx.group'.suite' = curve.Profile.mk (go!"SHAKE256")
    (functions crypto.sha3.SumSHAKE256 []) ∧
  transcriptBytes x.ctx.group'.list'.arr = rosterHash shake x.keys ∧
  x.ws.length = x.keys.length ∧ (∀ k ∈ x.keys, k.arr.length = 66) ∧
  (∀ w ∈ x.ws, CanonicalScalar w) ∧
  ∃ q, rosterSum shake (rosterHash shake x.keys) x.keys x.keys.length = some q ∧
    q.z ≠ 0 ∧ transcriptBytes x.ctx.group'.pk'.arr = pack ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩ ∧
    weightsMatch shake (rosterHash shake x.keys) x.keys x.ws x.keys.length

def signedCollection (x : SessionSource) (l r : Loc) (st : round) (m : List w8)
    (ns : List PublicNonce) (own : ShareBytes) (received xs : List ShareBytes) : IProp GF :=
  iprop(collecting l r st m x.keys x.ws ns x.pair own received xs ∗
    ⌜x.linked st ∧ x.signedResult m ns own⌝)

-- Recover the fixed inputs once, before the peer pairs arrive.
omit package_sem in
theorem open_session_source (c : Context) (ks : List RosterKey) (ws : List scalar)
    (o : sessionOptions) (m fresh : List w8) (l : Loc) :
    newRound (GF := GF) c ks DFrac.discard o m fresh shake l interface.nil ⊢
      ∃ (r : Loc) (st : round) (ns : List PublicNonce) (pk : RosterKey) (own : PublicNonce),
        let x := SessionSource.mk c ks ws pk fresh m (decide (o.msg' = Loc.null)) own st.finish'
        iprop(pendingRound l r st ns shake x.early m pk own ks x.secret (x.nonce "1") (x.nonce "2") ∗
          ⌜x.initialized ∧ x.linked st ∧ st.numNonces' = W64 1⌝) := by
  iintro new
  ihave opened := new_round_roster c ks o m fresh shake l $$ new
  icases opened with ⟨%r,%st,%ns,%pk,%own,pending,%facts⟩
  obtain ⟨width,len,matched,index,count,group,output⟩ := facts
  iexists r,st,ns,pk,own
  isplitl [pending]
  · simp only [SessionSource.secret,SessionSource.nonce]
    iexact pending
  ipureintro
  exact ⟨⟨matched,width,len,output⟩,⟨index,group⟩,count⟩

-- Keep the exact finish result when ownership passes to CombineSig.
theorem wp_session_sign (x : SessionSource) (l r : Loc) (st : round)
    (m : List w8) (len : m.length = 32) (ns : List PublicNonce)
    (group : x.grouped (GF := GF)) (opened : x.initialized) (link : x.linked st)
    (full : st.numNonces' = st.nonces'.len) :
    let shares := List.replicate ns.length (zero_val ShareBytes)
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      st.group'.keys' ↦*□ x.keys ∗ st.group'.weights' ↦*□ x.ws ∗
      pendingRound l r st ns shake x.early x.original x.key x.pair x.keys x.secret
        (x.nonce "1") (x.nonce "2") }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"Sign")) (Val #(array.mk 32 m)))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      (∃ (z : ShareBytes) (bound : GoSlice),
        signedCollection x l r
          {consumed st with group' := {st.group' with message' := bound}, numShares' := W64 1}
          m ns z [] (shares.set (sint.nat st.index') z) ∗
        p ↦ PartialSignature.mk z ∗ ⌜err = interface.nil⌝) ∨
      (l ↦ Session.mk r ∗ r ↦ consumed st ∗ st.nonces' ↦* ns ∗
        st.group'.keys' ↦*□ x.keys ∗ st.group'.weights' ↦*□ x.ws ∗
        st.shares' ↦* shares ∗ parseFailure p err (go!"partial signing failed") ∗
        ⌜∃ w z, x.ws[sint.nat st.index']? = some w ∧
          FinishResult shake st.group' st.index' x.early x.original m x.key x.pair ns w
            x.secret (x.nonce "1") (x.nonce "2") z false⌝) }} := by
  intro shares
  wp_start_folded as ⟨#keys,#weights,pending⟩
  obtain ⟨_,_,_,_,_,count,_,canonical,_⟩ := group
  obtain ⟨w,slot,valid⟩ := signer_weight x.ctx x.keys x.ws x.key opened.1 count canonical
  have weight : x.ws[sint.nat st.index']? = some w := by rw [link.1]; exact slot
  wp_apply wp_start_collection l r st m len ns shake x.early x.original x.key x.pair x.keys
    x.secret (x.nonce "1") (x.nonce "2") x.ws w weight valid full
    $$ [$keys $weights $pending] as %p %err ⟨%z,%ok,%result,rest⟩
  · iexact Hpkg2
  iapply HΦ
  cases ok
  · simp only [Bool.false_eq_true,ite_false]
    iright
    icases rest with ⟨session,state,pairs,ks,ws,items,err⟩
    iframe
    ipureintro
    exact ⟨w,z,weight,result⟩
  simp only [ite_true]
  icases rest with ⟨%bound,state,ptr,%success⟩
  ileft
  iexists z,bound
  iunfold signedCollection
  iframe
  ipureintro
  have pk : st.group'.pk' = x.ctx.group'.pk' := by rw [link.2]
  rw [link.1] at result
  refine ⟨⟨⟨link.1,?_⟩,st.group',w,pk,slot,result⟩,success⟩
  change {st.group' with message' := bound} = {x.ctx.group' with message' := bound}
  rw [link.2]

variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]

-- The terminal case retains the failure or returns a cache entry
-- whose bytes are tied to the nonce pair and local signature.
theorem wp_session_submit (rejects : PreparationSound)
    (x : SessionSource) (l r ptr : Loc) (st : round) (z : ShareBytes)
    (room : st.numShares' ≠ st.shares'.len)
    (m : List w8) (ns : List PublicNonce) (xs received : List ShareBytes) (own : ShareBytes)
    (group : x.grouped (GF := GF)) (opened : x.initialized)
    (primitive : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 []) shake.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 []) shake.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (convert131 : SliceArraySpec (GF := GF) 131) :
    let all := submitted st xs z
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      curveReady ∗ ptr ↦ PartialSignature.mk z ∗
      signedCollection x l r st m ns own received xs }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"CombineSig")) (Val #ptr))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
      ptr ↦ PartialSignature.mk z ∗
      if (collected st).numShares' = st.shares'.len then
        l ↦ Session.mk r ∗ st.group'.keys' ↦*□ x.keys ∗ st.group'.weights' ↦*□ x.ws ∗
        st.nonces' ↦* ns ∗ st.shares' ↦* all ∗ st.group'.message' ↦* m ∗
        ((r ↦ collected st ∗ ⌜done = false⌝ ∗ parseFailure Loc.null err (go!"invalid partial signatures") ∗
          ⌜∃ sig, CombineResult shake st.group' m x.keys x.ws ns all sig false⌝) ∨
         (∃ (final : Loc) (sig : GoArray w8 132),
          r ↦ {(collected st) with final' := final} ∗ final ↦ Signature.mk sig ∗
          ⌜done = true ∧ err = interface.nil ∧ x.transcript m ns own all sig⌝))
      else signedCollection x l r (collected st) m ns own (received ++ [z]) all ∗
        ⌜done = false ∧ err = interface.nil⌝ }} := by
  intro all
  wp_start_folded as ⟨#ready,share,round⟩
  iunfold signedCollection at round
  icases round with ⟨collect,%facts⟩
  obtain ⟨link,signedOk⟩ := facts
  obtain ⟨size,distinct,base,suite,digest,count,kw,weights,agg⟩ := group
  have plain : st.group'.tweak' = zero_val scalar := by rw [link.2]; exact base
  have alg : st.group'.suite' = x.ctx.group'.suite' := by rw [link.2]
  have id : transcriptBytes st.group'.suite'.id' = text shake.id := by rw [alg,suite]; rfl
  have expand : st.group'.suite'.expand' = functions crypto.sha3.SumSHAKE256 [] := by rw [alg,suite]
  rw [← expand] at primitive expand32
  wp_apply wp_submit_collection l r ptr st z room m x.keys x.ws ns xs received own x.pair
    kw weights count (by rw [plain]; exact ⟨rfl,by change 0 < n; decide⟩) shake id primitive expand32 convert32 convert66 convert131
    $$ [$ready $share $collect] as %done %err ⟨share,result⟩
  iapply HΦ
  iframe
  by_cases full : (collected st).numShares' = st.shares'.len
  · have eq : st.numShares' + W64 1 = st.shares'.len := full
    simp only [ite_eq_left full,ite_eq_left eq]
    icases result with ⟨session,#ks,#ws,pairs,items,msg,%last,terminal⟩
    iframe
    isplitl []
    · iexact ks
    isplitl []
    · iexact ws
    ihave cases := terminal_collection rejects r st shake m x.keys x.ws ns all done err full $$ terminal
    icases cases with (bad | ⟨%final,%sig,state,cache,%ok⟩)
    · ileft
      iexact bad
    iright
    iexists final,sig
    iframe
    ipureintro
    obtain ⟨g,w,pk,weight,signedResult⟩ := signedOk
    obtain ⟨nonces,shares,_⟩ := last
    rw [link.1] at nonces shares
    exact ⟨ok.1,ok.2.1,session_trace shake x.ctx x.keys x.ws x.key x.fresh x.original m
      x.early x.pair x.callback ns st.shares'.len w own all (received ++ [z]) g st.group' sig plain
      size distinct kw count digest agg opened.1 opened.2.1 opened.2.2.1 weight nonces shares
      pk (by rw [link.2]) opened.2.2.2 signedResult ok.2.2.1⟩
  have ne : st.numShares' + W64 1 ≠ st.shares'.len := full
  simp only [ite_eq_right full,ite_eq_right ne]
  icases result with ⟨state,%ok⟩
  iunfold signedCollection
  iframe
  ipureintro
  exact ⟨⟨link,signedOk⟩,ok⟩

-- FinalSig exposes the same pointer on every read of this completed round.
omit [DecidableEq PublicNonce] [go.IsStrictlyComparable field.ty field]
    [go.IsStrictlyComparable scalar.ty scalar]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] in
theorem wp_session_final (x : SessionSource) (l r : Loc) (st : round)
    (m : List w8) (ns : List PublicNonce) (own : ShareBytes)
    (xs : List ShareBytes) (sig : GoArray w8 132) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      l ↦ Session.mk r ∗ r ↦ st ∗ st.final' ↦ Signature.mk sig ∗
      ⌜x.transcript m ns own xs sig⌝ }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"FinalSig")) (Val #()))
    {{ RET #st.final'; l ↦ Session.mk r ∗ r ↦ st ∗ st.final' ↦ Signature.mk sig ∗
      ⌜st.final' ≠ Loc.null ∧ x.transcript m ns own xs sig⌝ }} := by
  wp_start_folded as ⟨session,state,stored,%trace⟩
  ihave %nonnull := typedPointsto_not_null _ _ _ $$ stored
  wp_apply wp_final_sig l r st $$ [$session $state] as ⟨session,state⟩
  iapply HΦ
  iframe
  ipureintro
  exact ⟨nonnull,trace⟩

end
end Perennial
