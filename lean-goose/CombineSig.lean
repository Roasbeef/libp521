import Combine
import SessionRead
import ParseKeys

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

-- A nil argument short-circuits before Go reads the session.
theorem wp_combineSig_nil (l : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"CombineSig")) (Val #Loc.null))
    {{ (err : GoInterface), RET (PairV #false #err);
      parseFailure Loc.null err (go!"unexpected partial signature") }} := by
  wp_start
  wp_auto
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists err
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

theorem wp_combineSig_closed (l r ptr : Loc) (state : round) (hp : ptr ≠ Loc.null)
    (closed : state.numShares' = W64 0 ∨ state.numShares' = state.shares'.len) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      l ↦ Session.mk r ∗ r ↦ state }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"CombineSig")) (Val #ptr))
    {{ (err : GoInterface), RET (PairV #false #err); l ↦ Session.mk r ∗ r ↦ state ∗
      parseFailure Loc.null err (go!"unexpected partial signature") }} := by
  wp_start as ⟨session,state⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ session
  ihave %hr := typedPointsto_not_null _ _ _ $$ state
  iStructNamed session
  iStructNamed state
  wp_auto
  rw [decide_eq_false hp]
  wp_auto
  by_cases zero : state.numShares' = W64 0
  case' pos =>
    rw [decide_eq_true zero]
    wp_auto
  case' neg =>
    rw [decide_eq_false zero]
    wp_auto
    rw [decide_eq_true (closed.resolve_left zero)]
    wp_auto
  all_goals
    wp_apply errors.New.wp_proof _ as %err ⟨ptrE,msg⟩
    iapply HΦ
    isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr [ptrE msg]
    · iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩

def submitted (st : round) (xs : List ShareBytes) (z : ShareBytes) :=
  xs.set (sint.Z (peerSlot st.index' st.numShares')).toNat z

def collected (st : round) : round := {st with numShares' := st.numShares' + W64 1}

-- The count advances before Combine runs. A rejected final share
-- therefore leaves the round full and the cached signature unchanged.
def collectionResult (r : Loc) (st : round) (sp : Spec.Profile) (m : List w8)
    (keys : List (GoArray w8 66)) (ws : List scalar) (ns : List PublicNonce)
    (xs : List ShareBytes) (done : Bool) (err : GoInterface) : IProp GF :=
  if sint.Z (collected st).numShares' < sint.Z st.shares'.len then
    iprop(r ↦ collected st ∗ ⌜done = false ∧ err = interface.nil⌝)
  else iprop(∃ (sig : GoArray w8 132) (ok : Bool),
    ⌜CombineResult sp st.group' m keys ws ns xs sig ok⌝ ∗
    if ok then
      if PackedValid ((expandBytes (compactBytes sig.arr)).take 66) ∧ wideValue ((expandBytes (compactBytes sig.arr)).drop 66) < n then
        ∃ final : Loc, r ↦ {(collected st) with final' := final} ∗
          final ↦ Signature.mk (array.mk 132 (expandBytes (compactBytes sig.arr))) ∗ ⌜done = true ∧ err = interface.nil⌝
      else r ↦ collected st ∗ ⌜done = false⌝ ∗ parseFailure Loc.null err (go!"noncanonical signature")
    else r ↦ collected st ∗ ⌜done = false⌝ ∗ parseFailure Loc.null err (go!"invalid partial signatures"))

variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]

theorem wp_combineSig (l r ptr : Loc) (st : round) (z : ShareBytes)
    (legal : 1 ≤ sint.Z st.numShares' ∧ sint.Z st.numShares' < sint.Z st.shares'.len)
    (m : List w8) (keys : List (GoArray w8 66)) (ws : List scalar) (ns : List PublicNonce)
    (xs : List ShareBytes) (dq : DFrac)
    (width : ∀ pair ∈ ns, pair.First'.arr.length = 66 ∧ pair.Second'.arr.length = 66)
    (kw : ∀ k ∈ keys, k.arr.length = 66) (sw : ∀ x ∈ xs, x.arr.length = 66)
    (weights : ∀ w ∈ ws, CanonicalScalar w) (count : ws.length = keys.length)
    (tweakOk : CanonicalScalar st.group'.tweak')
    (sp : Spec.Profile) (hid : transcriptBytes st.group'.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) st.group'.suite'.expand' sp.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) st.group'.suite'.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (convert131 : SliceArraySpec (GF := GF) 131) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      curveReady ∗ l ↦ Session.mk r ∗ r ↦ st ∗ ptr ↦ PartialSignature.mk z ∗
      st.group'.keys' ↦*{dq} keys ∗ st.group'.weights' ↦*{dq} ws ∗ st.nonces' ↦* ns ∗
      st.shares' ↦* xs ∗ st.group'.message' ↦* m }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"CombineSig")) (Val #ptr))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
      l ↦ Session.mk r ∗ ptr ↦ PartialSignature.mk z ∗
      st.group'.keys' ↦*{dq} keys ∗ st.group'.weights' ↦*{dq} ws ∗ st.nonces' ↦* ns ∗
      st.shares' ↦* submitted st xs z ∗ st.group'.message' ↦* m ∗
      collectionResult r st sp m keys ws ns (submitted st xs z) done err }} := by
  wp_start as ⟨#ready,session,state,share,roster,coeffs,pairs,items,msg⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ session
  ihave %hr := typedPointsto_not_null _ _ _ $$ state
  ihave %hp := typedPointsto_not_null _ _ _ $$ share
  iStructNamed session
  iStructNamed state
  iStructNamed share
  ihave %zl := array_len _ _ _ _ $$ z
  wp_auto
  rw [decide_eq_false hp]
  wp_auto
  rw [decide_eq_false (show st.numShares' ≠ W64 0 by word)]
  wp_auto
  rw [decide_eq_false (show st.numShares' ≠ st.shares'.len by word)]
  wp_auto
  wp_apply wp_peer l r st st.numShares' $$ [round group index finish nonces shares numNonces numShares final]
    as ⟨session,state⟩
  · isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply typedPointsto_combine _ _ _ hr
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  have bound := peer_bounds st.index' _ _ legal.1 legal.2
  rw [ite_eq_left (And.intro bound.1 bound.2.1)]
  ihave %dims := ownSlice_len _ _ _ $$ items
  have size : xs.length = (sint.Z st.shares'.len).toNat := dims.1
  iStructNamed session
  iStructNamed state
  wp_apply wp_store_slice_index st.shares' _ xs z $$ [items] as items
  · iframe
    ipureintro
    omega
  ihave share : (ptr ↦ PartialSignature.mk z : IProp GF) $$ [z]
  · iapply typedPointsto_combine _ _ _ hp
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_if_destruct
  · iapply HΦ
    simp only [collectionResult,collected,submitted,ite_eq_left Hif]
    iframe
    isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitl
    · iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    simp
  wp_method_call
  wp_auto
  have updated : ∀ x ∈ submitted st xs z, x.arr.length = 66 := by
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with h | h
    · exact sw x h
    · subst x; omega
  unfold submitted at updated
  wp_apply wp_combine st.group' st.nonces' st.shares' m keys ws ns
    (xs.set (sint.Z (peerSlot st.index' st.numShares')).toNat z) (DFrac.own 1)
    width kw updated weights count sp hid primitive expand32 convert32 convert66 tweakOk dq
    $$ [$ready $roster $coeffs $pairs $items $msg] as %sig %ok ⟨roster,coeffs,pairs,items,msg,%hc⟩
  cases ok
  · wp_apply errors.New.wp_proof _ as %err ⟨ptrE,reason⟩
    iapply HΦ
    simp only [collectionResult,collected,submitted,ite_eq_right Hif]
    iframe
    isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iexists sig, false
    isplitr
    · ipureintro; exact hc
    simp only [Bool.false_eq_true,ite_false]
    isplitr [ptrE reason]
    · iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr
    · ipureintro; trivial
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  wp_auto
  wp_apply wp_Compact sig.arr
  ihave %len := array_len _ _ _ _ $$ wire
  change (131 : Int) = ↑(compactBytes sig.arr).length at len
  ihave buf := slice_array wire_ptr 131 (array.mk 131 (compactBytes sig.arr))
    (by change (compactBytes sig.arr).length < _; omega) $$ wire
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 131 - W64 0 = W64 131 by rfl]
  wp_apply wp_parseSignature _ (compactBytes sig.arr) (DFrac.own 1) (by omega) convert131 convert66
    $$ [$buf] as %loc %err ⟨-,parsed⟩
  let restored := expandBytes (compactBytes sig.arr)
  by_cases valid : PackedValid (restored.take 66) ∧ wideValue (restored.drop 66) < n
  · rw [ite_eq_left valid]
    icases parsed with ⟨output,%herr⟩
    subst err
    wp_auto
    iapply HΦ
    simp only [collectionResult,collected,submitted,ite_eq_right Hif]
    iframe
    isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iexists sig, true
    isplitr
    · ipureintro; exact hc
    rw [ite_eq_left rfl,ite_eq_left valid]
    iexists loc
    isplitr [output]
    · iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iframe
    ipureintro
    simp
  rw [ite_eq_right valid]
  iunfold parseFailure at parsed
  icases parsed with ⟨%e,%h,pe,reason⟩
  obtain ⟨rfl,rfl⟩ := h
  wp_auto
  iapply HΦ
  simp only [collectionResult,collected,submitted,ite_eq_right Hif]
  iframe
  isplitl [round]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iexists sig, true
  isplitr
  · ipureintro; exact hc
  rw [ite_eq_left rfl,ite_eq_right valid]
  isplitr [pe reason]
  · iapply typedPointsto_combine _ _ _ hr
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  isplitr
  · ipureintro; simp
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩
end
end Perennial
