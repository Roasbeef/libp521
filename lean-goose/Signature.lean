import Encode

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521.Spec

set_option maxRecDepth 4000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]


theorem wp_signature (r : List w8) (z : List w64) (hr : r.length = 66) (hz : z.length = 9) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (Val (@! signature)) (Val #(array.mk 66 r))) (Val #(array.mk 9 z)))
    {{ (sig : GoArray w8 132), RET #sig;
      ⌜(sig.arr.map UInt8.ofBitVec).toArray =
        (r.map UInt8.ofBitVec).toArray ++ be 66 (decodeWords (array.mk 9 z))⌝ }} := by
  wp_start
  wp_auto
  -- The two copies partition the output at the end of the x coordinate.
  let dst := slice.mk sig_ptr (W64 132) (W64 132)
  let zeros := List.replicate 66 (zero_val w8)
  let left := slice.slice dst w8 (W64 0) (W64 66)
  let right := slice.slice dst w8 (W64 66) (W64 132)
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  ihave bytes := slice_array sig_ptr 132 (zero_val (GoArray w8 132)) (by decide) $$ sig
  ihave src := slice_array r_ptr 66 (array.mk 66 r) (by simp [hr]) $$ r
  rw [show (zero_val (GoArray w8 132)).arr = zeros ++ zeros by rfl]
  icases (ownSlice_split_all (W64 66) dst (DFrac.own 1)
    (zeros ++ zeros) limit).1 $$ bytes with ⟨head,tail⟩
  rw [show (zeros ++ zeros).take (sint.nat (W64 66)) = zeros by rfl,
    show (zeros ++ zeros).drop (sint.nat (W64 66)) = zeros by rfl]
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) sig_ptr) (W64 66-W64 0)
      (W64 132-W64 0) = left by rfl,
    show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0, show W64 66 - W64 0 = W64 66 by rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) left zeros _ r (DFrac.own 1)
    $$ [$head $src] as %n1 ⟨%hn1,head,-⟩
  wp_method_call
  wp_auto
  wp_apply wp_scalar_bytes z hz
  have width : (bigBytes z).length = 66 := by
    have size := congrArg Array.size (bigBytes_eq z hz)
    simpa [be] using size
  ihave encoded := slice_array b_ptr 66 (array.mk 66 (bigBytes z)) (by simp [width]) $$ b
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) sig_ptr) (W64 132-W64 66)
      (W64 132-W64 66) = right by rfl,
    show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0, show W64 66 - W64 0 = W64 66 by rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) right zeros _ (bigBytes z) (DFrac.own 1)
    $$ [$tail $encoded] as %n2 ⟨%hn2,tail,-⟩
  have len : zeros.length = 66 := List.length_replicate
  rw [len,hr,width,List.take_of_length_le (Nat.le_of_eq hr),
    List.take_of_length_le (Nat.le_of_eq width),List.drop_of_length_le (Nat.le_of_eq len),
    List.append_nil,List.append_nil]
  ihave joined : (dst ↦* (r ++ bigBytes z) : IProp GF) $$ [head tail]
  · iapply (ownSlice_split_all (W64 66) dst (DFrac.own 1) (r ++ bigBytes z) limit).2
    rw [show sint.nat (W64 66) = r.length by rw [hr]; rfl,
      List.take_left,List.drop_left]
    iframe
  rw [ownSlice_unseal]
  iunfold ownSliceDef at joined
  icases joined with (nil | ⟨out,_⟩)
  · icases nil with %h
    have e := congrArg (fun s : GoSlice => s.len) h.1
    exact False.elim ((by decide : W64 132 ≠ W64 0) e)
  rw [show sint.Z dst.len = 132 by rfl]
  wp_auto
  iapply HΦ
  ipureintro
  rw [← bigBytes_eq z hz]
  apply Array.toList_inj.mp
  simp

end
end Perennial
