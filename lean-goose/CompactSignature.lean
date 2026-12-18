import KeyBytes
import Compact

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

set_option maxHeartbeats 9000000
set_option maxRecDepth 6000

def compactBytes (bs : List w8) : List w8 :=
  let h := bs[0]?.getD 0 ||| (bs[66]?.getD 0 <<< W64 1)
  (h :: (bs.drop 1).take 65) ++ bs.drop 67

def expandBytes (bs : List w8) : List w8 :=
  let h := bs[0]?.getD 0
  ((h &&& W8 253) :: (bs.drop 1).take 65) ++ ((h >>> W64 1) &&& W8 1) :: bs.drop 66

theorem compactBytes_len {xs : List w8} (len : xs.length = 132) :
    (compactBytes xs).length = 131 := by simp [compactBytes,len]

theorem expandBytes_len {xs : List w8} (len : xs.length = 131) :
    (expandBytes xs).length = 132 := by simp [expandBytes,len]

theorem split66 (xs : List w8) (n : Nat) (h : xs.length = 66+n) :
    ∃ (b : w8) (x z : List w8), x.length = 65 ∧ z.length = n ∧ xs = (b::x) ++ z := by
  cases xs with
  | nil => simp at h; omega
  | cons b xs =>
    refine ⟨b,xs.take 65,xs.drop 65,?_,?_,by simp⟩
    · rw [List.length_take]; simp only [List.length_cons] at h; omega
    · rw [List.length_drop]; simp only [List.length_cons] at h; omega

theorem compactBytes_parts (r s : w8) (x z : List w8) (hx : x.length = 65) :
    compactBytes ((r::x) ++ s::z) = ((r ||| (s <<< W64 1)) :: x) ++ z := by
  have d : ((r::x) ++ s::z)[66]? = some s := by
    rw [List.getElem?_append_right (by simp [hx]),List.length_cons,hx]
    rfl
  unfold compactBytes
  rw [d,show ((r::x) ++ s::z).drop 67 = z by
    rw [show 67 = (r::x).length + 1 by simp [hx],← List.drop_drop,List.drop_left];rfl]
  simp only [List.cons_append,List.getElem?_cons_zero,Option.getD_some,List.drop_succ_cons,
    List.drop_zero,show (x ++ s::z).take 65 = x by rw [← hx,List.take_left]]

theorem expandBytes_parts (b : w8) (x z : List w8) (hx : x.length = 65) :
    expandBytes ((b::x) ++ z) = ((b &&& W8 253) :: x) ++ ((b >>> W64 1) &&& W8 1) :: z := by
  unfold expandBytes
  rw [show ((b::x) ++ z).drop 66 = z by
    rw [show 66 = (b::x).length by simp [hx],List.drop_left]]
  simp only [List.cons_append,List.getElem?_cons_zero,Option.getD_some,List.drop_succ_cons,
    List.drop_zero,show (x ++ z).take 65 = x by rw [← hx,List.take_left]]

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_Compact (xs : List w8) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! Compact)) (Val #(array.mk 132 xs)))
    {{ RET #(array.mk 131 (compactBytes xs)); True }} := by
  wp_start
  wp_auto
  ihave %size := array_len _ _ _ _ $$ sig
  have len : xs.length = 132 := by change (132:Int) = ↑xs.length at size; omega
  obtain ⟨r,x,z,hx,hz,rfl⟩ := split66 xs 66 len
  obtain _ | ⟨s,z⟩ := z
  · contradiction
  rw [compactBytes_parts _ _ _ _ hx]
  let src := slice.mk sig_ptr (W64 132) (W64 132)
  let dst := slice.mk wire_ptr (W64 131) (W64 131)
  let h := r ||| (s <<< W64 1)
  ihave data := slice_array sig_ptr 132 (array.mk 132 ((r::x) ++ s::z)) (by simp [hx]; simp at hz; omega) $$ sig
  ihave bytes := slice_array wire_ptr 131 (zero_val (GoArray w8 131)) (by decide) $$ wire
  rw [show arrayIndexRef w8 (sint.Z (W64 0)) sig_ptr =
    sliceIndexRef w8 (sint.Z (W64 0)) src by rfl]
  wp_apply wp_load_slice_index src (sint.Z (W64 0)) ((r::x) ++ s::z) (DFrac.own 1) r
    (by decide) $$ [data] as data
  · iframe; ipureintro; rfl
  rw [show arrayIndexRef w8 (sint.Z (W64 66)) sig_ptr =
    sliceIndexRef w8 (sint.Z (W64 66)) src by rfl]
  wp_apply wp_load_slice_index src (sint.Z (W64 66)) ((r::x) ++ s::z) (DFrac.own 1) s
    (by decide) $$ [data] as data
  · iframe
    ipureintro
    rw [show (sint.Z (W64 66)).toNat = 66 by rfl,List.getElem?_append_right (by simp [hx]),List.length_cons,hx]
    rfl
  wp_apply wp_store_slice_index (t := go.byte) src (sint.Z (W64 0)) ((r::x) ++ s::z)
    h $$ [data] with data
  · isplitl [data]
    · iexact data
    ipureintro; rw [len]; decide
  rw [show ((r::x) ++ s::z).set 0 h = ((h::x) ++ s::z) by rfl]

  let lhs := h::x
  let zeros := List.replicate 66 (zero_val w8)
  let suffix := List.replicate 65 (zero_val w8)
  have width : lhs.length = 66 := by simp [lhs,hx]
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  have endAt : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 131 := by decide
  rw [show (zero_val (GoArray w8 131)).arr = zeros ++ suffix by rfl]
  icases (ownSlice_split_all (W64 66) dst (DFrac.own 1) (zeros ++ suffix) endAt).1 $$ bytes
    with ⟨first,last⟩
  icases (ownSlice_split_all (W64 66) src (DFrac.own 1) (lhs ++ s::z) limit).1 $$ data
    with ⟨firstIn,lastIn⟩
  rw [show (zeros ++ suffix).take (sint.nat (W64 66)) = zeros by rfl,
    show (zeros ++ suffix).drop (sint.nat (W64 66)) = suffix by rfl,
    show sint.nat (W64 66) = lhs.length by rw [width]; rfl,List.take_left,List.drop_left]
  let dl := slice.slice dst w8 (W64 0) (W64 66)
  let sl := slice.slice src w8 (W64 0) (W64 66)
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) wire_ptr) (W64 66-W64 0)
    (W64 131-W64 0) = dl by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) sig_ptr) (W64 66-W64 0)
    (W64 132-W64 0) = sl by rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) dl zeros sl lhs (DFrac.own 1)
    $$ [$first $firstIn] as %n1 ⟨%hn1,first,firstIn⟩
  ihave source : (src ↦* (lhs ++ s::z) : IProp GF) $$ [firstIn lastIn]
  · iapply (ownSlice_split_all (W64 66) src (DFrac.own 1) (lhs ++ s::z) limit).2
    rw [show sint.nat (W64 66) = lhs.length by rw [width]; rfl,List.take_left,List.drop_left]
    iframe
  have next : 0 ≤ sint.Z (W64 67) ∧ sint.Z (W64 67) ≤ 132 := by decide
  icases (ownSlice_split_all (W64 67) src (DFrac.own 1) (lhs ++ s::z) next).1 $$ source
    with ⟨-,rest⟩
  rw [show (lhs ++ s::z).drop (sint.nat (W64 67)) = z by
    rw [show sint.nat (W64 67) = lhs.length+1 by rw [width]; rfl,← List.drop_drop,List.drop_left]; rfl]
  let dr := slice.slice dst w8 (W64 66) (W64 131)
  let sr := slice.slice src w8 (W64 67) (W64 132)
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) wire_ptr) (W64 131-W64 66)
    (W64 131-W64 66) = dr by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 67)) sig_ptr) (W64 132-W64 67)
    (W64 132-W64 67) = sr by rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) dr suffix sr z (DFrac.own 1)
    $$ [$last $rest] as %n2 ⟨%hn2,last,-⟩
  have zl : z.length = 65 := by simpa using hz
  rw [show zeros.length = 66 by rfl,show suffix.length = 65 by rfl,
    List.take_of_length_le (Nat.le_of_eq width),List.take_of_length_le (Nat.le_of_eq zl),
    List.drop_of_length_le (by rw [width];decide),List.drop_of_length_le (by rw [zl];decide),
    List.append_nil,List.append_nil]
  ihave joined : (dst ↦* (lhs ++ z) : IProp GF) $$ [first last]
  · iapply (ownSlice_split_all (W64 66) dst (DFrac.own 1) (lhs ++ z) endAt).2
    rw [show sint.nat (W64 66) = lhs.length by rw [width]; rfl,List.take_left,List.drop_left]
    iframe
  rw [ownSlice_unseal]
  iunfold ownSliceDef at joined
  icases joined with (nil | ⟨buf,_⟩)
  · icases nil with %bad
    have e := congrArg (fun s : GoSlice => s.len) bad.1
    exact False.elim ((by decide : W64 131 ≠ W64 0) e)
  rw [show sint.Z dst.len = 131 by rfl]
  wp_auto
  wp_end

theorem wp_ExpandSignature (xs : List w8) (len : xs.length = 131) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! ExpandSignature)) (Val #(array.mk 131 xs)))
    {{ RET #(array.mk 132 (expandBytes xs)); True }} := by
  obtain ⟨h,x,z,hx,hz,rfl⟩ := split66 xs 65 len
  rw [expandBytes_parts _ _ _ hx]
  wp_start
  wp_auto
  let src := slice.mk wire_ptr (W64 131) (W64 131)
  let dst := slice.mk sig_ptr (W64 132) (W64 132)
  let r := h &&& W8 253
  let s := (h >>> W64 1) &&& W8 1
  ihave data := slice_array wire_ptr 131 (array.mk 131 ((h::x) ++ z)) (by simp [hx,hz]) $$ wire
  ihave bytes := slice_array sig_ptr 132 (zero_val (GoArray w8 132)) (by decide) $$ sig
  rw [show arrayIndexRef w8 (sint.Z (W64 0)) wire_ptr =
    sliceIndexRef w8 (sint.Z (W64 0)) src by rfl]
  wp_apply wp_load_slice_index src (sint.Z (W64 0)) ((h::x) ++ z) (DFrac.own 1) h
    (by decide) $$ [data] as data
  · iframe; ipureintro; rfl
  rw [show (zero_val (GoArray w8 132)).arr = List.replicate 132 (zero_val w8) by rfl,
    show arrayIndexRef w8 (sint.Z (W64 66)) sig_ptr =
    sliceIndexRef w8 (sint.Z (W64 66)) dst by rfl]
  wp_apply wp_store_slice_index (t := go.byte) dst (sint.Z (W64 66))
    (List.replicate 132 (zero_val w8)) s $$ [bytes] with bytes
  · isplitl [bytes]
    · iexact bytes
    ipureintro; decide
  rw [show arrayIndexRef w8 (sint.Z (W64 0)) wire_ptr =
    sliceIndexRef w8 (sint.Z (W64 0)) src by rfl]
  wp_apply wp_load_slice_index src (sint.Z (W64 0)) ((h::x) ++ z) (DFrac.own 1) h
    (by decide) $$ [data] as data
  · iframe; ipureintro; rfl
  wp_apply wp_store_slice_index (t := go.byte) src (sint.Z (W64 0)) ((h::x) ++ z)
    r $$ [data] with data
  · isplitl [data]
    · iexact data
    ipureintro; rw [len]; decide
  rw [show ((h::x) ++ z).set 0 r = ((r::x) ++ z) by rfl]
  let lhs := r::x
  let zeros := List.replicate 66 (zero_val w8)
  let suffix := List.replicate 65 (zero_val w8)
  have width : lhs.length = 66 := by simp [lhs,hx]
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 131 := by decide
  have endAt : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  rw [show (List.replicate 132 (zero_val w8)).set 66 s = zeros ++ s::suffix by rfl]
  icases (ownSlice_split_all (W64 66) dst (DFrac.own 1) (zeros ++ s::suffix) endAt).1 $$ bytes
    with ⟨first,last⟩
  icases (ownSlice_split_all (W64 66) src (DFrac.own 1) (lhs ++ z) limit).1 $$ data
    with ⟨firstIn,lastIn⟩
  rw [show (zeros ++ s::suffix).take (sint.nat (W64 66)) = zeros by rfl,
    show (zeros ++ s::suffix).drop (sint.nat (W64 66)) = s::suffix by rfl,
    show sint.nat (W64 66) = lhs.length by rw [width]; rfl,List.take_left,List.drop_left]
  let dl := slice.slice dst w8 (W64 0) (W64 66)
  let sl := slice.slice src w8 (W64 0) (W64 66)
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) sig_ptr) (W64 66-W64 0)
    (W64 132-W64 0) = dl by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) wire_ptr) (W64 66-W64 0)
    (W64 131-W64 0) = sl by rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) dl zeros sl lhs (DFrac.own 1)
    $$ [$first $firstIn] as %n1 ⟨%hn1,first,-⟩
  rw [show zeros.length = 66 by rfl,List.take_of_length_le (Nat.le_of_eq width),
    List.drop_of_length_le (by rw [width];decide),List.append_nil]
  ihave dest : (dst ↦* (lhs ++ s::suffix) : IProp GF) $$ [first last]
  · iapply (ownSlice_split_all (W64 66) dst (DFrac.own 1) (lhs ++ s::suffix) endAt).2
    rw [show sint.nat (W64 66) = lhs.length by rw [width]; rfl,List.take_left,List.drop_left]
    iframe
  have next : 0 ≤ sint.Z (W64 67) ∧ sint.Z (W64 67) ≤ 132 := by decide
  icases (ownSlice_split_all (W64 67) dst (DFrac.own 1) (lhs ++ s::suffix) next).1 $$ dest
    with ⟨head,rest⟩
  rw [show (lhs ++ s::suffix).drop (sint.nat (W64 67)) = suffix by
    rw [show sint.nat (W64 67) = lhs.length+1 by rw [width]; rfl,← List.drop_drop,List.drop_left]; rfl]
  let dr := slice.slice dst w8 (W64 67) (W64 132)
  let sr := slice.slice src w8 (W64 66) (W64 131)
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 67)) sig_ptr) (W64 132-W64 67)
    (W64 132-W64 67) = dr by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) wire_ptr) (W64 131-W64 66)
    (W64 131-W64 66) = sr by rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) dr suffix sr z (DFrac.own 1)
    $$ [$rest $lastIn] as %n2 ⟨%hn2,last,-⟩
  rw [show suffix.length = 65 by rfl,List.take_of_length_le (Nat.le_of_eq hz),
    List.drop_of_length_le (by rw [hz];decide),List.append_nil]
  ihave joined : (dst ↦* (lhs ++ s::z) : IProp GF) $$ [head last]
  · iapply (ownSlice_split_all (W64 67) dst (DFrac.own 1) (lhs ++ s::z) next).2
    rw [show sint.nat (W64 67) = lhs.length+1 by rw [width]; rfl,
      ← List.drop_drop,List.drop_left,List.take_add,List.take_left,List.drop_left,
      List.take_add,List.take_left,List.drop_left]
    iframe
  rw [ownSlice_unseal]
  iunfold ownSliceDef at joined
  icases joined with (nil | ⟨buf,_⟩)
  · icases nil with %bad
    have e := congrArg (fun s : GoSlice => s.len) bad.1
    exact False.elim ((by decide : W64 132 ≠ W64 0) e)
  rw [show sint.Z dst.len = 132 by rfl]
  wp_auto
  wp_end

end
end Perennial
