import SessionRead

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]


open github_com.roasbeef.libp521.internal.curve

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000

-- The local slot is set before the session is published. Its two
-- compressed commitments occupy consecutive halves of the wire pair.
theorem wp_public_nonce (l r : Loc) (state : github_com.roasbeef.libp521.schnorr.musig2.round) (ns : List PublicNonce)
    (xs ys : List w8) (hx : xs.length = 67) (hy : ys.length = 67)
    (inside : 0 ≤ sint.Z state.index')
    (slot : ns[(sint.Z state.index').toNat]? =
      some (PublicNonce.mk (array.mk 67 xs) (array.mk 67 ys))) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      l ↦ Session.mk r ∗ r ↦ state ∗ state.nonces' ↦* ns }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"PublicNonce")) (Val #()))
    {{ RET #(array.mk 134 (xs ++ ys)); l ↦ Session.mk r ∗ r ↦ state ∗ state.nonces' ↦* ns }} := by
  wp_start as ⟨session,state,items⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ session
  ihave %hr := typedPointsto_not_null _ _ _ $$ state
  iStructNamed session
  iStructNamed state
  wp_auto
  ihave %len := ownSlice_len _ _ _ $$ items
  have eq : ns.length = (sint.Z state.nonces'.len).toNat := len.1
  have bound := (List.getElem?_eq_some_iff.mp slot).choose
  rw [ite_eq_left (show 0 ≤ sint.Z state.index' ∧
    sint.Z state.index' < sint.Z state.nonces'.len by omega)]
  wp_apply wp_load_slice_index state.nonces' _ ns (DFrac.own 1) _ inside $$ [items] as items
  · iframe
    ipureintro
    exact slot
  iStructNamed n
  let first := n_ptr.[PublicNonce, go!"First"]
  let second := n_ptr.[PublicNonce, go!"Second"]
  let dst := slice.mk buf_ptr (W64 134) (W64 134)
  let zeros := List.replicate 67 (zero_val w8)
  let left := slice.slice dst w8 (W64 0) (W64 67)
  let right := slice.slice dst w8 (W64 67) (W64 134)
  have limit : 0 ≤ sint.Z (W64 67) ∧ sint.Z (W64 67) ≤ 134 := by decide
  ihave bytes := slice_array buf_ptr 134 (zero_val (GoArray w8 134)) (by decide) $$ buf
  ihave src := slice_array first 67 (array.mk 67 xs) (by simp [hx]) $$ First
  rw [show (zero_val (GoArray w8 134)).arr = zeros ++ zeros by rfl]
  icases (ownSlice_split_all (W64 67) dst (DFrac.own 1)
    (zeros ++ zeros) limit).1 $$ bytes with ⟨head,tail⟩
  rw [show (zeros ++ zeros).take (sint.nat (W64 67)) = zeros by rfl,
    show (zeros ++ zeros).drop (sint.nat (W64 67)) = zeros by rfl]
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr) (W64 67-W64 0)
      (W64 134-W64 0) = left by rfl,
    show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0, show W64 67 - W64 0 = W64 67 by rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) left zeros _ xs (DFrac.own 1)
    $$ [$head $src] as %n1 ⟨%hn1,head,-⟩
  ihave encoded := slice_array second 67 (array.mk 67 ys) (by simp [hy]) $$ Second
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 67)) buf_ptr) (W64 134-W64 67)
      (W64 134-W64 67) = right by rfl,
    show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0, show W64 67 - W64 0 = W64 67 by rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) right zeros _ ys (DFrac.own 1)
    $$ [$tail $encoded] as %n2 ⟨%hn2,tail,-⟩
  have len : zeros.length = 67 := List.length_replicate
  rw [len,hx,hy,List.take_of_length_le (Nat.le_of_eq hx),
    List.take_of_length_le (Nat.le_of_eq hy),List.drop_of_length_le (Nat.le_of_eq len),
    List.append_nil,List.append_nil]
  ihave joined : (dst ↦* (xs ++ ys) : IProp GF) $$ [head tail]
  · iapply (ownSlice_split_all (W64 67) dst (DFrac.own 1) (xs ++ ys) limit).2
    rw [show sint.nat (W64 67) = xs.length by rw [hx]; rfl,
      List.take_left,List.drop_left]
    iframe
  rw [ownSlice_unseal]
  iunfold ownSliceDef at joined
  icases joined with (nil | ⟨out,_⟩)
  · icases nil with %h
    have e := congrArg (fun s : GoSlice => s.len) h.1
    exact False.elim ((by decide : W64 134 ≠ W64 0) e)
  rw [show sint.Z dst.len = 134 by rfl]
  wp_auto
  iapply HΦ
  iframe
  isplitl [round]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply typedPointsto_combine _ _ _ hr
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end
end Perennial
