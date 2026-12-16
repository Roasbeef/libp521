import Search
import ParseKeys
import PackedPoint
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

-- Only the local slot and the prefix preceding the next peer are occupied.
-- The all-zero encoding is a valid pair in this profile.
def freshNonce (index count : w64) (own : PublicNonce) (ns : List PublicNonce)
    (pair : PublicNonce) : Prop :=
  own ≠ pair ∧ pair ∉ ns.take (sint.nat (peerSlot index count))

instance [DecidableEq PublicNonce] (index count : w64) (own : PublicNonce)
    (ns : List PublicNonce) (pair : PublicNonce) :
    Decidable (freshNonce index count own ns pair) := by
  unfold freshNonce
  infer_instance

-- Keep the element type abstract so the same equality rule applies
-- here and in slices.Contains.
omit package_sem in
private theorem wp_equal_load {V : Type} [DecidableEq V] [ZeroVal V]
    [TypedPointsto (GF := GF) V] (t : go.GoType)
    [IntoValTyped (GF := GF) V t] [go.IsStrictlyComparable t V]
    (x y : V) (l : Loc) :
    {{ (l ↦ y : IProp GF) }}
      (App (Val (GoInstruction (GoOp GoEquals t)))
        (Pair (Val #x) (App (Val (GoInstruction (GoLoad t))) (Val #l))))
    {{ RET #(decide (x = y)); l ↦ y }} := by
  iintro %Φ data HΦ
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable (t := t) (V := V) x y)
  wp_apply IntoValTyped.wp_load (t := t) _ _ _ $$ data as data
  iapply HΦ
  iframe

local notation "nonceTy" => go.SliceType PublicNonce.ty
variable [DecidableEq PublicNonce] [go.IsStrictlyComparable PublicNonce.ty PublicNonce]
variable [go.IsStrictlyComparable field.ty field]
variable [FuncUnfold slices.Index' [nonceTy,PublicNonce.ty] (slices.Index.impl nonceTy PublicNonce.ty)]
variable [FuncUnfold slices.Contains [nonceTy,PublicNonce.ty] (slices.Contains.impl nonceTy PublicNonce.ty)]

def registerError (doneFlag : Bool) (err : GoInterface) (reason : GoString) : IProp GF :=
  iprop(⌜doneFlag = false⌝ ∗ parseFailure Loc.null err reason)

-- The two length-66 conversions split the wire input at the boundary
-- between commitments. The incoming count includes the local pair.
theorem wp_register (l r : Loc) (state : round) (ns : List PublicNonce)
    (xs ys : List w8) (hx : xs.length = 66) (hy : ys.length = 66)
    (legal : 1 ≤ sint.Z state.numNonces' ∧ sint.Z state.numNonces' ≤ sint.Z state.nonces'.len)
    (own : PublicNonce) (slot : 0 ≤ sint.Z state.index' ∧ sint.Z state.index' < sint.Z state.nonces'.len)
    (localPair : ns[sint.nat state.index']? = some own)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    let pair := PublicNonce.mk (array.mk 66 xs) (array.mk 66 ys)
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      isPkgInit (PROP := IProp GF) pkg_id.slices ∗
      l ↦ Session.mk r ∗ r ↦ state ∗ state.nonces' ↦* ns }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"RegisterPubNonce"))
        (Val #(array.mk 132 (xs ++ ys))))
    {{ (finished : Bool) (err : GoInterface), RET (PairV #finished #err);
      l ↦ Session.mk r ∗
      if state.numNonces' = state.nonces'.len then
        r ↦ state ∗ state.nonces' ↦* ns ∗ registerError finished err (go!"all nonces already registered")
      else if PackedValid xs ∧ PackedValid ys ∧
          freshNonce state.index' state.numNonces' own ns pair then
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
  let src := slice.mk buf_ptr (W64 132) (W64 132)
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  ihave bytes := slice_array buf_ptr 132 (array.mk 132 (xs ++ ys))
    (by simp [hx,hy]) $$ buf
  icases (ownSlice_split_all (W64 66) src (DFrac.own 1)
    (xs ++ ys) limit).1 $$ bytes with ⟨first,second⟩
  rw [show sint.nat (W64 66) = xs.length by rw [hx]; rfl,
    List.take_left,List.drop_left]
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr) (W64 66-W64 0)
      (W64 132-W64 0) = slice.slice src w8 (W64 0) (W64 66) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) hx $$ first as first
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) buf_ptr) (W64 132-W64 66)
      (W64 132-W64 66) = slice.slice src w8 (W64 66) (W64 132) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) hy $$ second as second
  rw [show ((66 : Nat) : Int) = 66 by rfl]
  wp_auto
  wp_apply wp_peer l r state state.numNonces'
    $$ [round group index finish nonces shares numNonces numShares final] as ⟨session,state⟩
  · isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply typedPointsto_combine _ _ _ hr
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iStructNamed session
  iStructNamed state
  wp_apply wp_ValidPacked xs hx convert66
  by_cases leftOK : PackedValid xs
  case' neg =>
    rw [decide_eq_false leftOK]
    simp only [leftOK,_root_.false_and,ite_false]
    wp_auto
  case' pos =>
    rw [decide_eq_true leftOK]
    wp_auto
    wp_apply wp_ValidPacked ys hy convert66
    by_cases rightOK : PackedValid ys
    case' neg =>
      rw [decide_eq_false rightOK]
      simp only [rightOK,_root_.false_and,_root_.and_false,ite_false]
      wp_auto
    case' pos =>
      rw [decide_eq_true rightOK]
      wp_auto
      rw [ite_eq_left slot]
      rw [show PublicNonce.mk (array.mk 66 xs) (array.mk 66 ys) = pair by rfl]
      wp_apply +noauto wp_load_slice_index state.nonces' _ ns (DFrac.own 1) own slot.1
        $$ [items] as items
      · iframe; ipureintro; exact localPair
      wp_apply wp_equal_load PublicNonce.ty own pair n_ptr $$ n as n
      by_cases same : own = pair
      case' pos =>
        rw [decide_eq_true same]
        have bad : ¬freshNonce state.index' state.numNonces' own ns pair := fun h => h.1 same
        simp only [bad,_root_.and_false,ite_false]
        wp_auto
      case' neg =>
        rw [decide_eq_false same]
        wp_auto
        let next := peerSlot state.index' state.numNonces'
        have bound := peer_bounds state.index' _ _ legal.1 room
        have range : 0 ≤ sint.Z next ∧ sint.Z next ≤ sint.Z state.nonces'.len :=
          ⟨bound.1,Int.le_of_lt bound.2.1⟩
        ihave %wf := ownSlice_wf _ _ _ $$ items
        ihave %dims := ownSlice_len _ _ _ $$ items
        have count : ns.length = (sint.Z state.nonces'.len).toNat := dims.1
        icases (ownSlice_split_all next state.nonces' (DFrac.own 1) ns range).1 $$ items
          with ⟨already,free⟩
        rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z next ∧
          sint.Z next ≤ sint.Z state.nonces'.cap from
          ⟨by decide,range.1,Int.le_trans range.2 wf.2⟩)]
        wp_auto
        wp_apply wp_slice_contains (S := nonceTy) (E := PublicNonce.ty)
          (slice.slice state.nonces' PublicNonce (W64 0) next) (DFrac.own 1)
          (ns.take (sint.nat next)) pair $$ [$already] as already
        ihave items : (state.nonces' ↦* ns : IProp GF) $$ [already free]
        · iapply (ownSlice_split_all next state.nonces' (DFrac.own 1) ns range).2
          iframe
        by_cases duplicate : pair ∈ ns.take (sint.nat next)
        case' pos =>
          rw [decide_eq_true duplicate]
          have bad : ¬freshNonce state.index' state.numNonces' own ns pair := fun h => h.2 duplicate
          simp only [bad,_root_.and_false,ite_false]
          wp_auto
        case neg =>
          rw [decide_eq_false duplicate]
          wp_auto
          rw [ite_eq_left (And.intro bound.1 bound.2.1)]
          wp_apply wp_store_slice_index state.nonces' _ ns pair $$ [items] as items
          · iframe; ipureintro; omega
          iapply HΦ
          have fresh : freshNonce state.index' state.numNonces' own ns pair := ⟨same,duplicate⟩
          rw [ite_eq_left (And.intro leftOK (And.intro rightOK fresh))]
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
