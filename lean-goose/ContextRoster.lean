import NewContext
import SignRoster

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr.musig2
open github_com.roasbeef.libp521.internal.curve (SigningGroup scalar)
open P521 P521.Spec

set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable [GooseExts]

theorem weights_canonical (sp : Spec.Profile) (digest : Bytes) (ks : List RosterKey)
    (ws : List scalar) (parity : Nat) (size : ws.length = ks.length)
    (weights : weightsMatch sp digest ks ws ks.length parity) :
    ∀ w ∈ ws, CanonicalScalar w := by
  intro w hw
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hw
  have bound : i < ks.length := size ▸ hi
  obtain ⟨v,hv,canonical,_⟩ := weights i bound ks[i] (List.getElem?_eq_getElem bound)
  rw [List.getElem?_eq_getElem hi,eq] at hv
  exact Option.some.inj hv ▸ canonical

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

-- On success the signed coefficients cover every key. Freeze both
-- slices before giving the callback its read permission.
theorem group_roster (pr : internal.curve.Profile) (sp : Spec.Profile)
    (ks : List RosterKey) (g : SigningGroup) :
    groupResult (GF := GF) pr sp ks [] g true ⊢
      |={⊤}=> ∃ ws : List scalar, g.keys' ↦*□ ks ∗ g.weights' ↦*□ ws ∗
        g.message' ↦* ([] : List w8) ∗ ⌜2 ≤ ks.length ∧ distinctKeys ks ks.length ∧ g.suite' = pr ∧
          transcriptBytes g.list'.arr = rosterHash sp ks ∧
          ws.length = ks.length ∧ (∀ w ∈ ws, CanonicalScalar w) ∧
          ∃ q, rosterSum sp (rosterHash sp ks) ks ks.length = some q ∧
            q.z ≠ 0 ∧ transcriptBytes g.pk'.arr = be 66 (q.x*q.z^(p-2)%p) ∧
            weightsMatch sp (rosterHash sp ks) ks ws ks.length (rosterY q)⌝ := by
  classical
  unfold groupResult
  dsimp only
  split
  · iintro %bad
    cases bad.1
  rename_i valid
  cases sum : rosterSum sp (rosterHash sp ks) ks ks.length with
  | none =>
    iintro %bad
    cases bad.1
  | some q =>
    dsimp only
    split
    · iintro %bad
      cases bad.1
    iintro ⟨%ws,keys,weights,empty,%ok⟩
    imod (freeze_roster g ks ws) $$ [$keys $weights] with ⟨#keys,#weights⟩
    imodintro
    iexists ws
    isplitl []
    · iexact keys
    isplitl []
    · iexact weights
    iframe
    ipureintro
    obtain ⟨_,suite,digest,pk,size,coeffs⟩ := ok
    exact ⟨Nat.le_of_not_gt (fun h => valid (.inl h)),
      Classical.byContradiction (fun h => valid (.inr h)),suite,digest,size,
      weights_canonical _ _ _ _ _ size coeffs,q,rfl,by assumption,pk,coeffs⟩

-- A nil error excludes each constructor failure. The context and
-- the signing group own distinct slices with the same ordered keys.
theorem context_roster (key : Option PrivateKey) (sort : Bool)
    (ptrs : List Loc) (ks : List RosterKey) (l : Loc)
    (width : ∀ k ∈ ks, k.arr.length = 67) :
    contextResult (GF := GF) key sort ptrs ks l interface.nil ⊢
      |={⊤}=> ∃ (c : Context) (out : List RosterKey) (ws : List scalar),
        l ↦ c ∗ c.keys' ↦* out ∗ c.group'.keys' ↦*□ out ∗
        c.group'.weights' ↦*□ ws ∗ c.group'.message' ↦* ([] : List w8) ∗
        ⌜key = some c.key' ∧ orderedRoster sort ks out ∧
          c.keys'.len = c.group'.keys'.len ∧ 2 ≤ out.length ∧ distinctKeys out out.length ∧
          c.group'.suite' = internal.curve.Profile.mk (go!"SHAKE256")
            (functions crypto.sha3.SumSHAKE256 []) ∧
          transcriptBytes c.group'.list'.arr = rosterHash Spec.shake out ∧
          ws.length = out.length ∧ (∀ k ∈ out, k.arr.length = 67) ∧
          (∀ w ∈ ws, CanonicalScalar w) ∧
          (∃ q, rosterSum Spec.shake (rosterHash Spec.shake out) out out.length = some q ∧
            q.z ≠ 0 ∧ transcriptBytes c.group'.pk'.arr = be 66 (q.x*q.z^(p-2)%p) ∧
            weightsMatch Spec.shake (rosterHash Spec.shake out) out ws out.length (rosterY q)) ∧
          ∃ pk, matchedSigner c out pk⌝ := by
  unfold contextResult
  cases key with
  | none =>
    iintro fail
    iunfold parseFailure at fail
    icases fail with ⟨%e,%bad,-⟩
    cases bad.2
  | some k =>
    dsimp only
    iintro ⟨%self,%ok,%pub,rest⟩
    cases ok
    · simp only [Bool.false_eq_true,ite_false] at *
      iunfold parseFailure at rest
      icases rest with ⟨%e,%bad,-⟩
      cases bad.2
    simp only [ite_true] at *
    split
    · iunfold parseFailure at rest
      icases rest with ⟨%e,%bad,-⟩
      cases bad.2
    icases rest with ⟨%out,%order,rest⟩
    by_cases found : self ∈ out
    · rw [ite_eq_left found]
      icases rest with ⟨%index,%g,%valid,%slot,group,rest⟩
      cases valid
      · simp only [Bool.false_eq_true,ite_false] at *
        iunfold parseFailure at rest
        icases rest with ⟨%e,%bad,-⟩
        cases bad.2
      simp only [ite_true] at *
      icases rest with ⟨%sl,items,ctx,-⟩
      imod group_roster _ _ _ _ $$ group with ⟨%ws,#keys,#weights,empty,%facts⟩
      ihave %a := ownSlice_len _ _ _ $$ items
      ihave %b := ownSlice_len _ _ _ $$ keys
      imodintro
      iexists Context.mk k sl index g,out,ws
      iframe
      isplitl []
      · iexact keys
      isplitl []
      · iexact weights
      ipureintro
      obtain ⟨size,distinct,suite,digest,count,canonical,aggregate⟩ := facts
      refine ⟨rfl,order,?_,size,distinct,suite,digest,count,?_,canonical,aggregate,self,?_⟩
      · change sl.len = g.keys'.len
        word
      · intro x hx
        apply width
        unfold orderedRoster at order
        split at order
        · exact order.1.mem_iff.mpr hx
        · exact order ▸ hx
      · split at pub
        · rename_i good
          exact ⟨good.1,good.2,slot.1,slot.2,pub⟩
        · cases pub.1
    · rw [ite_eq_right found]
      iunfold parseFailure at rest
      icases rest with ⟨%e,%bad,-⟩
      cases bad.2

end
end Perennial
