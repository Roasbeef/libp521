import ParsePoint
import PackedBytes
import Compressed
import HashScalar
import Lift
import ParseScalar

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521
set_option exponentiation.threshold 2048
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

def packedSEC : List w8 → List w8
  | tag :: b :: bs => (b ||| ((tag &&& W8 1) <<< W64 7)) :: bs
  | _ => []

def unpackedSEC : List w8 → List w8
  | b :: bs => (W8 2 + (b >>> W64 7)) :: (b &&& W8 127) :: bs
  | _ => []

abbrev PackedValid (bs : List w8) :=
  let x := wideValue bs % 2^527
  x < p ∧ rootValue x * rootValue x % p = rhsValue x

def Packed (s : Spec.Triple) (out : GoArray w8 66) (ok : Bool) :=
  if s.z = 0 then ok = false ∧ out = zero_val (GoArray w8 66)
  else ok = true ∧ (out.arr.map UInt8.ofBitVec).toArray =
    Spec.pack ⟨s.x*s.z^(p-2)%p,s.y*s.z^(p-2)%p,1⟩

theorem packedSEC_bytes (bs : List w8) :
    ((packedSEC bs).map UInt8.ofBitVec).toArray =
      Spec.packSEC (bs.map UInt8.ofBitVec).toArray := by
  match bs with
  | [] | [_] => rfl
  | t :: b :: xs =>
    simp only [packedSEC,Spec.packSEC,List.map_cons]
    congr 2

theorem packedSEC_compressed {q : Spec.Triple} {k : GoArray w8 67}
    (h : Compressed q k true) : Packed q (array.mk 66 (packedSEC k.arr)) true := by
  unfold Compressed at h
  unfold Packed
  split
  · rename_i e; rw [ite_eq_left e] at h; exact False.elim ((by decide : true ≠ false) h.1)
  · rename_i e; rw [ite_eq_right e] at h
    refine ⟨rfl,?_⟩
    rw [show (array.mk 66 (packedSEC k.arr)).arr = packedSEC k.arr by rfl,
      packedSEC_bytes,h.2]
    have tag_eq (y : Nat) : UInt8.ofNat (2+y%2) = 2 + (y%2).toUInt8 := by
      rcases (show y%2 = 0 ∨ y%2 = 1 by omega) with e | e <;> rw [e] <;> decide
    rw [tag_eq]
    exact Spec.packSEC_eq ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩ (Nat.mod_lt _ (by decide : 0 < p))

theorem unpacked_values (b : w8) (bs : List w8) (len : bs.length = 65) :
    wideValue ((b &&& W8 127) :: bs) = wideValue (b :: bs) % 2^527 ∧
    (W8 2 + (b >>> W64 7) - W8 2).toNat = wideValue (b :: bs) / 2^527 ∧
    wideValue (b :: bs) / 2^527 ≤ 1 := by
  have bits : (b &&& W8 127).toNat = b.toNat%128 ∧
      (W8 2 + (b >>> W64 7) - W8 2).toNat = b.toNat/128 := by
    revert b; decide
  have tail := Spec.num_tail_bound (bs.map UInt8.ofBitVec)
  simp only [wideValue,List.map_cons,Spec.num_cons,List.length_map,len,UInt8.toNat_ofBitVec,
    bits.1,bits.2] at tail ⊢
  have byte := b.isLt
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]




theorem wp_Pack (input : List w8) (width : input.length = 67)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! Pack)) (Val #(array.mk 67 input)))
    {{ RET #(array.mk 66 (packedSEC input)); True }} := by
  obtain _ | ⟨tag,bs⟩ := input
  · contradiction
  have len : bs.length = 66 := by simpa using width
  wp_start
  wp_auto
  let src := slice.mk sec_ptr (W64 67) (W64 67)
  ihave data := slice_array sec_ptr 67 (array.mk 67 (tag :: bs)) (by simp [len]) $$ sec
  have limit : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ 67 := by decide
  icases (ownSlice_split_all (W64 1) src (DFrac.own 1) (tag :: bs) limit).1 $$ data
    with ⟨head,tail⟩
  rw [show (tag :: bs).drop (sint.nat (W64 1)) = bs by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 1)) sec_ptr) (W64 67 - W64 1)
      (W64 67 - W64 1) = slice.slice src w8 (W64 1) (W64 67) by rfl]
  wp_apply convert66 _ bs (DFrac.own 1) len $$ tail as tail
  ihave whole : (src ↦* (tag :: bs) : IProp GF) $$ [head tail]
  · iapply (ownSlice_split_all (W64 1) src (DFrac.own 1) (tag :: bs) limit).2
    rw [show (tag :: bs).drop (sint.nat (W64 1)) = bs by rfl]
    iframe

  obtain _ | ⟨b,rest⟩ := bs
  · contradiction
  let dst := slice.mk buf_ptr (W64 66) (W64 66)
  ihave bytes := slice_array buf_ptr 66 (array.mk 66 (b :: rest)) (by simp [len]) $$ buf
  rw [show arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr =
    sliceIndexRef w8 (sint.Z (W64 0)) dst by rfl]
  wp_apply wp_load_slice_index dst (sint.Z (W64 0)) (b :: rest) (DFrac.own 1) b
    (by decide) $$ [bytes] as bytes
  · iframe; ipureintro; rfl
  rw [show arrayIndexRef w8 (sint.Z (W64 0)) sec_ptr =
    sliceIndexRef w8 (sint.Z (W64 0)) src by rfl]
  wp_apply wp_load_slice_index src (sint.Z (W64 0)) (tag :: b :: rest) (DFrac.own 1) tag
    (by decide) $$ [whole] as whole
  · iframe; ipureintro; rfl

  let v := b ||| ((tag &&& W8 1) <<< W64 7)
  wp_apply wp_store_slice_index (t := go.byte) dst (sint.Z (W64 0)) (b :: rest)
    v $$ [bytes] with bytes
  · isplitl [bytes]
    · iexact bytes
    ipureintro; rw [len]; decide
  rw [ownSlice_unseal]
  iunfold ownSliceDef at bytes
  icases bytes with (nil | ⟨buf,_⟩)
  · icases nil with %h
    have e := congrArg (fun s : GoSlice => s.len) h.1
    exact False.elim ((by decide : W64 66 ≠ W64 0) e)
  wp_auto
  rw [show sint.Z dst.len = 66 by rfl]
  wp_auto
  rw [packedSEC]
  wp_end

theorem wp_Unpack (input : List w8) (len : input.length = 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! Unpack)) (Val #(array.mk 66 input)))
    {{ RET #(array.mk 67 (unpackedSEC input)); True }} := by
  obtain _ | ⟨b,bs⟩ := input
  · contradiction
  wp_start
  wp_auto
  let inp := slice.mk buf_ptr (W64 66) (W64 66)
  ihave src := slice_array buf_ptr 66 (array.mk 66 (b :: bs)) (by simp [len]) $$ buf
  rw [show arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr =
    sliceIndexRef w8 (sint.Z (W64 0)) inp by rfl]
  wp_apply wp_load_slice_index inp (sint.Z (W64 0)) (b :: bs) (DFrac.own 1) b
    (by decide) $$ [src] as src
  · iframe; ipureintro; rfl
  let tagByte := W8 2 + (b >>> W64 7)
  let dst := slice.mk sec_ptr (W64 67) (W64 67)
  ihave bytes := slice_array sec_ptr 67 (zero_val (GoArray w8 67)) (by decide) $$ sec
  rw [show (zero_val (GoArray w8 67)).arr = List.replicate 67 (zero_val w8) by rfl]
  rw [show arrayIndexRef w8 (sint.Z (W64 0)) sec_ptr =
        sliceIndexRef w8 (sint.Z (W64 0)) dst by rfl]
  wp_apply wp_store_slice_index (t := go.byte) dst (sint.Z (W64 0)) (List.replicate 67 (zero_val w8))
    tagByte $$ [bytes] with bytes
  · isplitl [bytes]
    · iexact bytes
    ipureintro
    decide
  rw [show (List.replicate 67 (zero_val w8)).set 0 tagByte =
    tagByte :: List.replicate 66 (zero_val w8) by rfl]

  rw [show arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr =
    sliceIndexRef w8 (sint.Z (W64 0)) inp by rfl]
  wp_apply wp_load_slice_index inp (sint.Z (W64 0)) (b :: bs) (DFrac.own 1) b
    (by decide) $$ [src] as src
  · iframe; ipureintro; rfl
  wp_apply wp_store_slice_index (t := go.byte) inp (sint.Z (W64 0)) (b :: bs)
    (b &&& W8 127) $$ [src] with src
  · isplitl [src]
    · iexact src
    ipureintro; rw [len]; decide
  have width : ((b &&& W8 127) :: bs).length = 66 := len
  have limit : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ 67 := by decide
  icases (ownSlice_split_all (W64 1) dst (DFrac.own 1)
    (tagByte :: List.replicate 66 (zero_val w8)) limit).1 $$ bytes with ⟨head,tail⟩
  rw [show (tagByte :: List.replicate 66 (zero_val w8)).drop (sint.nat (W64 1)) =
    List.replicate 66 (zero_val w8) by rfl]
  let dstTail := slice.slice dst w8 (W64 1) (W64 67)
  let source := slice.mk buf_ptr (W64 66) (W64 66)
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 1)) sec_ptr) (W64 67-W64 1)
    (W64 67-W64 1) = dstTail by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr) (W64 66-W64 0)
    (W64 66-W64 0) = source by rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0]; rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) dstTail
    (List.replicate 66 (zero_val w8)) source ((b &&& W8 127) :: bs) (DFrac.own 1) $$ [$tail $src] as %n ⟨%hn,tail,src⟩
  rw [List.length_replicate,List.take_of_length_le (Nat.le_of_eq width),
    List.drop_of_length_le (by rw [List.length_replicate,width]; decide),List.append_nil]

  -- Rejoin the slices before Go reads the array by value.
  ihave buf : (dst ↦* (tagByte :: (b &&& W8 127) :: bs) : IProp GF) $$ [head tail]
  · iapply (ownSlice_split_all (W64 1) dst (DFrac.own 1) (tagByte :: (b &&& W8 127) :: bs) limit).2
    rw [show (tagByte :: (b &&& W8 127) :: bs).take (sint.nat (W64 1)) = [tagByte] by rfl,
      show (tagByte :: (b &&& W8 127) :: bs).drop (sint.nat (W64 1)) = (b &&& W8 127) :: bs by rfl,
      show (tagByte :: List.replicate 66 (zero_val w8)).take (sint.nat (W64 1)) = [tagByte] by rfl]
    iframe
  rw [ownSlice_unseal]
  iunfold ownSliceDef at buf
  icases buf with (nil | ⟨sec,_⟩)
  · icases nil with %h
    have e := congrArg (fun s : GoSlice => s.len) h.1
    exact False.elim ((by decide : W64 67 ≠ W64 0) e)
  wp_auto
  rw [show sint.Z dst.len = 67 by rfl]

  rw [unpackedSEC]
  wp_end

variable [go.IsStrictlyComparable field.ty field]

theorem wp_parsePacked (bs : List w8) (len : bs.length = 66)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! parsePacked)) (Val #(array.mk 66 bs)))
    {{ (q : point) (ok : Bool), RET (PairV #q #ok);
      ⌜Lifted (wideValue bs % 2^527) (wideValue bs / 2^527) q ok⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_Unpack bs len
  obtain _ | ⟨b,rest⟩ := bs
  · contradiction
  rw [unpackedSEC]
  wp_apply wp_parsePoint _ ((b &&& W8 127) :: rest) len convert66 as %q %ok %h
  obtain ⟨x,y,_⟩ := unpacked_values b rest (by simpa using len)
  iapply HΦ
  ipureintro
  rwa [x,y] at h

theorem wp_ValidPacked (bs : List w8) (len : bs.length = 66)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! ValidPacked)) (Val #(array.mk 66 bs)))
    {{ RET #(decide (PackedValid bs)); True }} := by
  wp_start
  wp_auto
  wp_apply wp_parsePacked bs len convert66 as %q %ok %h
  have bound : wideValue bs / 2^527 ≤ 1 := by
    obtain _ | ⟨b,rest⟩ := bs
    · contradiction
    exact (unpacked_values b rest (by simpa using len)).2.2
  simp only [Lifted,bound,_root_.true_and] at h
  split at h
  · rename_i good
    rw [h.1,decide_eq_true good]
    wp_end
  · rename_i bad
    rw [h.1,decide_eq_false bad]
    wp_end

theorem wp_packed (q : point) (s : Spec.Triple) (h : PointEncodes q s)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (q @!! point.ty @!! go!"packed")) (Val #()))
    {{ (out : GoArray w8 66) (ok : Bool), RET (PairV #out #ok); ⌜Packed s out ok⌝ }} := by
  wp_start
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_compressed q s h as %sec %ok %enc
  have len : sec.arr.length = 67 := by
    unfold Compressed at enc
    split at enc
    · rw [enc.2]; rfl
    · have width := congrArg Array.size enc.2
      simpa [Spec.be] using width
  wp_apply wp_Pack sec.arr len convert66
  iapply HΦ
  ipureintro
  cases ok
  · unfold Compressed at enc
    split at enc
    · rename_i z
      rw [Packed,ite_eq_left z,enc.2]
      exact ⟨rfl,rfl⟩
    · exact False.elim (Bool.false_ne_true enc.1)
  · exact packedSEC_compressed enc

theorem wp_ValidSignature (bs : List w8) (len : bs.length = 132)
    [go.IsStrictlyComparable scalar.ty scalar] (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! ValidSignature)) (Val #(array.mk 132 bs)))
    {{ RET #(decide (PackedValid (bs.take 66) ∧ wideValue (bs.drop 66) < Spec.n));
       True }} := by
  wp_start
  wp_auto
  let src := slice.mk buf_ptr (W64 132) (W64 132)
  ihave data := slice_array buf_ptr 132 (array.mk 132 bs) (by simp [len]) $$ buf
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  icases (ownSlice_split_all (W64 66) src (DFrac.own 1) bs limit).1 $$ data
    with ⟨left,right⟩
  have ln : (bs.take 66).length = 66 := by simp [len]
  have rn : (bs.drop 66).length = 66 := by simp [len]
  rw [show sint.nat (W64 66) = 66 by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr) (W64 66 - W64 0)
      (W64 132 - W64 0) = slice.slice src w8 (W64 0) (W64 66) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) ln $$ left as left
  wp_apply wp_ValidPacked _ ln convert66
  by_cases valid : PackedValid (bs.take 66)
  · rw [decide_eq_true valid]
    wp_auto
    rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) buf_ptr) (W64 132 - W64 66)
      (W64 132 - W64 66) = slice.slice src w8 (W64 66) (W64 132) by rfl]
    wp_apply convert66 _ _ (DFrac.own 1) rn $$ right as right
    wp_apply wp_ValidScalar _ rn
    rw [show decide (PackedValid (bs.take 66) ∧ wideValue (bs.drop 66) < Spec.n) =
        decide (wideValue (bs.drop 66) < Spec.n) by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact and_iff_right valid]
    wp_end
  · rw [decide_eq_false valid,decide_eq_false (fun v => valid v.1)]
    wp_auto
    wp_end

end
end Perennial
