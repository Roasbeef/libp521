import Decode

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open encoding.binary

set_option maxHeartbeats 4000000

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [package_sem : encoding.binary.Assumptions]

-- The standard library builds a slice literal in high-to-low byte order.
-- The append rule handles both capacity reuse and allocation.
theorem wp_append64 (be : bigEndian) (dst : GoSlice) (xs : List w8) (v : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
      dst ↦* xs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (Val (be @!! bigEndian.ty @!! go!"AppendUint64")) (Val #dst)) (Val #v))
    {{ (out : GoSlice), RET #out;
      out ↦* (xs ++ (u64Le v).reverse) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as ⟨buf,cap⟩
  wp_auto

  wp_apply wp_slice_literal (V := w8) (t := go.byte) _
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨src,-⟩
  rw [u64Le_8]
  wp_apply wp_slice_append (st := go.SliceType go.byte) dst xs _ _ (DFrac.own 1)
    $$ [$buf $cap $src] as %out ⟨buf,cap,-⟩
  iapply HΦ
  iframe

theorem wp_global_append64 (dst : GoSlice) (xs : List w8) (v : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
      dst ↦* xs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (Val ((globalAddr BigEndian) @!! go.PointerType bigEndian.ty @!!
        go!"AppendUint64")) (Val #dst)) (Val #v))
    {{ (out : GoSlice), RET #out;
      out ↦* (xs ++ (u64Le v).reverse) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as ⟨buf,cap⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hinit := isInit_access $$ Hpkg
  icases Hinit with ⟨-, #Hbe, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hbe
  wp_apply (wp_load_struct_nofields (V := bigEndian) _ Hnn) as -
  wp_apply wp_append64 _ dst xs v $$ [$buf $cap] as %out ⟨buf,cap⟩
  iapply HΦ
  iframe
end

-- Relate the actual append order to the array used in the draft.
theorem frame_bytes (xs ys : List w8) (v : w64) (len : v.toNat = ys.length) :
    ((xs ++ (u64Le v).reverse ++ ys).map UInt8.ofBitVec).toArray =
      (xs.map UInt8.ofBitVec).toArray ++ P521.Spec.frame (ys.map UInt8.ofBitVec).toArray := by
  have cat (a b : List UInt8) : (a ++ b).toArray = a.toArray ++ b.toArray := by
    apply Array.toList_inj.mp
    simp
  simp only [List.map_append, cat, be_word, len, P521.Spec.frame,
    List.size_toArray, List.length_map, Array.append_assoc]

open github_com.roasbeef.libp521.internal.curve
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- Keep the input share so a caller can reuse a field in another transcript.
theorem wp_frame (dst data : GoSlice) (xs ys : List w8) (dq : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      dst ↦* xs ∗ ownSliceCap w8 dst (DFrac.own 1) ∗ data ↦*{dq} ys }}
      (App (App (Val (@! frame)) (Val #dst)) (Val #data))
    {{ (out : GoSlice), RET #out;
      ⌜((xs ++ (u64Le data.len).reverse ++ ys).map UInt8.ofBitVec).toArray =
        (xs.map UInt8.ofBitVec).toArray ++ P521.Spec.frame (ys.map UInt8.ofBitVec).toArray⌝ ∗
      out ↦* (xs ++ (u64Le data.len).reverse ++ ys) ∗
      ownSliceCap w8 out (DFrac.own 1) ∗ data ↦*{dq} ys }} := by
  wp_start as ⟨buf,cap,src⟩
  ihave %len := ownSlice_len _ _ _ $$ src
  wp_auto
  wp_apply wp_global_append64 dst xs data.len $$ [$buf $cap] as %mid ⟨buf,cap⟩
  wp_apply wp_slice_append (st := go.SliceType go.byte) mid _ data ys dq
    $$ [$buf $cap $src] as %out ⟨buf,cap,src⟩
  iapply HΦ
  iframe
  ipureintro
  apply frame_bytes
  rw [len.1]
  have pos := len.2
  simp [sint.nat,sint.Z,BitVec.toInt] at pos ⊢
  split at pos <;> simp_all <;> omega

end
end Perennial
