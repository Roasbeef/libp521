import KeyInit
import NodeKind

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.bip32

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.bip32.Assumptions]


set_option maxHeartbeats 4000000
theorem wp_newMaster_bad_length (seed : GoSlice)
    (bad : sint.Z seed.len < 32 ∨ 64 < sint.Z seed.len) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 }}
      (App (Val (@! NewMaster)) (Val #seed))
    {{ (err : GoInterfaceOk), RET (PairV #Loc.null #(interface.ok err));
      ⌜errors.IsPointerError err⌝ ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #(go!"seed must contain 32 to 64 bytes") -∗
        WP (App (Val #(methods err.ty go!"Error" err.v)) (Val #())) {{ Φ }} }} := by
  wp_start
  wp_auto
  wp_if_destruct
  · wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe
  change ¬sint.Z seed.len < 32 at Hif
  have long : sint.Z (W64 64) < sint.Z seed.len := bad.resolve_left Hif
  rw [decide_eq_true long]
  wp_auto
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  iframe

section
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]

theorem wp_privateKey_zero (chain : GoArray w8 64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 }}
      (App (App (Val (@! privateKey)) (Val #(zero_val (GoArray w8 66)))) (Val #chain))
    {{ (err : GoInterfaceOk), RET (PairV #Loc.null #(interface.ok err));
      ⌜errors.IsPointerError err⌝ ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #(go!"invalid zero private key") -∗
        WP (App (Val #(methods err.ty go!"Error" err.v)) (Val #())) {{ Φ }} }} := by
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 66 go.byte) (V := GoArray w8 66)
    (zero_val (GoArray w8 66)) (zero_val (GoArray w8 66)))
  wp_start
  wp_auto
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  iframe

-- The caller supplies reduced bytes. The constructor only rejects zero.
theorem wp_privateKey (bs : List w8) (width : bs.length = 66)
    (nz : array.mk 66 bs ≠ zero_val (GoArray w8 66)) (chain : GoArray w8 64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 }}
      (App (App (Val (@! privateKey)) (Val #(array.mk 66 bs))) (Val #chain))
    {{ (l : Loc), RET (PairV #l #interface.nil);
      l ↦ (ExtendedKey.mk (array.mk 67 (W8 0 :: bs)) chain) }} := by
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 66 go.byte) (V := GoArray w8 66)
    (array.mk 66 bs) (zero_val (GoArray w8 66)))
  wp_start
  wp_auto
  rw [decide_eq_false nz]
  wp_auto

  ihave %hl := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  let out_ptr := «$r0_ptr».[ExtendedKey, go!"key"]
  let tagByte := W8 0
  let dst := slice.mk out_ptr (W64 67) (W64 67)
  ihave bytes := slice_array out_ptr 67 (zero_val (GoArray w8 67)) (by decide) $$ key
  rw [show (zero_val (GoArray w8 67)).arr = tagByte :: List.replicate 66 (zero_val w8) by rfl]

  -- Split off the prefix so the copy owns only the 66-byte suffix.
  ihave src := slice_array d_ptr 66 (array.mk 66 bs) (by simp [width]) $$ d
  have limit : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ 67 := by decide
  icases (ownSlice_split_all (W64 1) dst (DFrac.own 1)
    (tagByte :: List.replicate 66 (zero_val w8)) limit).1 $$ bytes with ⟨head,tail⟩
  rw [show (tagByte :: List.replicate 66 (zero_val w8)).drop (sint.nat (W64 1)) =
    List.replicate 66 (zero_val w8) by rfl]
  let dstTail := slice.slice dst w8 (W64 1) (W64 67)
  let source := slice.mk d_ptr (W64 66) (W64 66)
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 1)) out_ptr) (W64 67-W64 1)
    (W64 67-W64 1) = dstTail by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) d_ptr) (W64 66-W64 0)
    (W64 66-W64 0) = source by rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0]; rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) dstTail
    (List.replicate 66 (zero_val w8)) source bs (DFrac.own 1) $$ [$tail $src] as %n ⟨%hn,tail,src⟩
  rw [List.length_replicate,List.take_of_length_le (Nat.le_of_eq width),
    List.drop_of_length_le (by simp [width]),List.append_nil]


  -- Recover the whole array before returning ownership of the node.
  ihave merged : (dst ↦* (tagByte :: bs) : IProp GF) $$ [head tail]
  · iapply (ownSlice_split_all (W64 1) dst (DFrac.own 1) (tagByte :: bs) limit).2
    rw [show (tagByte :: bs).take (sint.nat (W64 1)) = [tagByte] by rfl,
      show (tagByte :: bs).drop (sint.nat (W64 1)) = bs by rfl,
      show (tagByte :: List.replicate 66 (zero_val w8)).take (sint.nat (W64 1)) = [tagByte] by rfl]
    iframe
  rw [ownSlice_unseal]
  iunfold ownSliceDef at merged
  icases merged with (nil | ⟨out,_⟩)
  · icases nil with %h
    have e := congrArg (fun s : GoSlice => s.len) h.1
    exact False.elim ((by decide : W64 67 ≠ W64 0) e)

  iapply HΦ
  iapply typedPointsto_combine _ _ _ hl
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end

-- Reuse the constructor precondition to discharge the zero-node check.
theorem wp_isPrivate_constructed (l : Loc) (bs : List w8)
    (nz : array.mk 66 bs ≠ zero_val (GoArray w8 66)) (chain : GoArray w8 64)
    (dq : DFrac) [go.IsStrictlyComparable (go.ArrayType 67 go.byte) (GoArray w8 67)] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 ∗
      l ↦{dq} (ExtendedKey.mk (array.mk 67 (W8 0 :: bs)) chain) }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"IsPrivate")) (Val #()))
    {{ RET #true; l ↦{dq} (ExtendedKey.mk (array.mk 67 (W8 0 :: bs)) chain) }} := by
  have tagged : array.mk 67 (W8 0 :: bs) ≠ zero_val (GoArray w8 67) := by
    intro he
    exact nz (congrArg (fun a : GoArray w8 67 => array.mk 66 a.arr.tail) he)
  have result : (decide ((array.mk 67 (W8 0 :: bs)).arr[0]? = some (W8 0) ∧
      array.mk 67 (W8 0 :: bs) ≠ zero_val (GoArray w8 67))) = true :=
    decide_eq_true ⟨rfl,tagged⟩
  have h := wp_isPrivate (GF := GF) l (ExtendedKey.mk (array.mk 67 (W8 0 :: bs)) chain) dq
  simp only [result] at h
  exact h

end
end Perennial
