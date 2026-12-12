import Search
import ParseKeys
import SessionRead

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2
open github_com.roasbeef.libp521.internal.curve (PublicNonce field)
open P521 P521.Spec

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

def validCommitment (tag : w8) (bs : List w8) : Prop :=
  (tag = W8 2 ∨ tag = W8 3) ∧ wideValue bs < p ∧
    rootValue (wideValue bs) * rootValue (wideValue bs) % p = rhsValue (wideValue bs)

instance (tag : w8) (xs : List w8) : Decidable (validCommitment tag xs) := by
  unfold validCommitment
  infer_instance

local notation "nonceTy" => go.SliceType PublicNonce.ty
variable [DecidableEq PublicNonce] [go.IsStrictlyComparable PublicNonce.ty PublicNonce]
variable [go.IsStrictlyComparable field.ty field]
variable [FuncUnfold slices.Index' [nonceTy,PublicNonce.ty] (slices.Index.impl nonceTy PublicNonce.ty)]
variable [FuncUnfold slices.Contains [nonceTy,PublicNonce.ty] (slices.Contains.impl nonceTy PublicNonce.ty)]

def registerError (doneFlag : Bool) (err : GoInterface) (reason : GoString) : IProp GF :=
  iprop(⌜doneFlag = false⌝ ∗ parseFailure Loc.null err reason)

-- The two length-67 conversions split the wire input at the boundary
-- between commitments. The incoming count includes the local pair.
theorem wp_register (l r : Loc) (state : round) (ns : List PublicNonce)
    (a b : w8) (xs ys : List w8) (hx : xs.length = 66) (hy : ys.length = 66)
    (legal : 1 ≤ sint.Z state.numNonces' ∧ sint.Z state.numNonces' ≤ sint.Z state.nonces'.len)
    (convert67 : SliceArraySpec (GF := GF) 67) (convert66 : SliceArraySpec (GF := GF) 66) :
    let pair := PublicNonce.mk (array.mk 67 (a :: xs)) (array.mk 67 (b :: ys))
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      isPkgInit (PROP := IProp GF) pkg_id.slices ∗
      l ↦ Session.mk r ∗ r ↦ state ∗ state.nonces' ↦* ns }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"RegisterPubNonce"))
        (Val #(array.mk 134 ((a :: xs) ++ (b :: ys)))))
    {{ (finished : Bool) (err : GoInterface), RET (PairV #finished #err);
      l ↦ Session.mk r ∗
      if state.numNonces' = state.nonces'.len then
        r ↦ state ∗ state.nonces' ↦* ns ∗ registerError finished err (go!"all nonces already registered")
      else if validCommitment a xs ∧ validCommitment b ys ∧ pair ∉ ns then
        r ↦ {state with numNonces' := state.numNonces' + W64 1} ∗
        state.nonces' ↦* ns.set (sint.Z (peerSlot state.index' state.numNonces')).toNat pair ∗
        ⌜err = interface.nil ∧ finished = decide (state.numNonces' + W64 1 = state.nonces'.len)⌝
      else r ↦ state ∗ state.nonces' ↦* ns ∗
        registerError finished err (go!"invalid or duplicate nonce pair") }} := by
  intro pair
  wp_start as ⟨session,state,items⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ session
  ihave %hr := typedPointsto_not_null _ _ _ $$ state
  iStructNamed session
  iStructNamed state
  wp_auto
  wp_if_destruct
  · wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
    iapply HΦ
    rw [ite_eq_left Hif]
    iframe items
    isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr [ptr msg]
    · iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iunfold registerError
    isplitr
    · ipureintro; rfl
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  have room : sint.Z state.numNonces' < sint.Z state.nonces'.len := by word
  simp only [ite_eq_right Hif]
  let src := slice.mk buf_ptr (W64 134) (W64 134)
  have leftLen : (a :: xs).length = 67 := by simp [hx]
  have rightLen : (b :: ys).length = 67 := by simp [hy]
  have limit : 0 ≤ sint.Z (W64 67) ∧ sint.Z (W64 67) ≤ 134 := by decide
  ihave bytes := slice_array buf_ptr 134 (array.mk 134 ((a :: xs) ++ (b :: ys)))
    (by simp [hx,hy]) $$ buf
  icases (ownSlice_split_all (W64 67) src (DFrac.own 1)
    ((a :: xs) ++ (b :: ys)) limit).1 $$ bytes with ⟨first,second⟩
  rw [show sint.nat (W64 67) = (a :: xs).length by rw [leftLen]; rfl,
    List.take_left,List.drop_left]
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr) (W64 67-W64 0)
      (W64 134-W64 0) = slice.slice src w8 (W64 0) (W64 67) by rfl]
  wp_apply convert67 _ _ (DFrac.own 1) leftLen $$ first as first
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 67)) buf_ptr) (W64 134-W64 67)
      (W64 134-W64 67) = slice.slice src w8 (W64 67) (W64 134) by rfl]
  wp_apply convert67 _ _ (DFrac.own 1) rightLen $$ second as second
  rw [show ((67 : Nat) : Int) = 67 by rfl]
  wp_auto
  wp_apply wp_ValidPoint a xs hx convert66
  -- A malformed first point short-circuits validation of the second.
  -- Only two valid points can reach the duplicate check.
  by_cases leftOK : validCommitment a xs
  case' neg =>
    have left := leftOK
    unfold validCommitment at left
    rw [decide_eq_false left]
    simp only [leftOK,_root_.false_and,ite_false]
    wp_auto
  case' pos =>
    have left := leftOK
    unfold validCommitment at left
    rw [decide_eq_true left]
    wp_auto
    wp_apply wp_ValidPoint b ys hy convert66
    by_cases rightOK : validCommitment b ys
    case' pos =>
      have right := rightOK
      unfold validCommitment at right
      rw [decide_eq_true right]
      wp_auto
      wp_apply wp_slice_contains (S := nonceTy) (E := PublicNonce.ty)
        state.nonces' (DFrac.own 1) ns pair $$ [$items] as items
      by_cases duplicate : pair ∈ ns
      case' pos =>
        rw [decide_eq_true duplicate]
        simp only [duplicate,not_true_eq_false,_root_.and_false,ite_false]
        wp_auto
      case neg =>
        rw [decide_eq_false duplicate]
        wp_auto
        -- The peer index skips the local slot. The bounds theorem
        -- applies because a full roster returned above.
        wp_apply wp_peer l r state state.numNonces' $$ [round group index finish nonces shares numNonces numShares final]
          as ⟨session,state⟩
        · isplitl [round]
          · iapply typedPointsto_combine _ _ _ hl
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          iapply typedPointsto_combine _ _ _ hr
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        have bound := peer_bounds state.index' _ _ legal.1 room
        rw [ite_eq_left (And.intro bound.1 bound.2.1)]
        ihave %dims := ownSlice_len _ _ _ $$ items
        have count : ns.length = (sint.Z state.nonces'.len).toNat := dims.1
        iStructNamed session
        iStructNamed state
        wp_apply wp_store_slice_index state.nonces' _ ns pair $$ [items] as items
        · iframe
          ipureintro
          omega
        iapply HΦ
        rw [ite_eq_left (And.intro leftOK (And.intro rightOK duplicate))]
        iframe items
        isplitl [round]
        · iapply typedPointsto_combine _ _ _ hl
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · iapply typedPointsto_combine _ _ _ hr
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        ipureintro
        exact ⟨rfl,rfl⟩
    case' neg =>
      have right := rightOK
      unfold validCommitment at right
      rw [decide_eq_false right]
      simp only [rightOK,_root_.false_and,_root_.and_false,ite_false]
      wp_auto
  -- Each rejection below leaves the round and its nonce list intact.
  all_goals
    wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe items
    isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    isplitr [ptr msg]
    · iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iunfold registerError
    isplitr
    · ipureintro; rfl
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩

end
end Perennial
