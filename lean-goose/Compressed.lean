import Lift

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 4500000
set_option exponentiation.threshold 2048

def Compressed (s : Triple) (out : GoArray w8 67) (ok : Bool) :=
  if s.z = 0 then ok = false ∧ out = zero_val (GoArray w8 67)
  else
    let x := s.x*s.z^(p-2)%p
    let y := s.y*s.z^(p-2)%p
    ok = true ∧ (out.arr.map UInt8.ofBitVec).toArray =
      #[UInt8.ofNat (2 + y%2)] ++ be 66 x

-- Relate the low bit in the first limb to the SEC prefix before
-- substituting the affine coordinates into the byte calculation.
private theorem serialized (x y : Nat) (xw yw : List w64)
    (xl : xw.length = 9) (xval : decodeWords (array.mk 9 xw) = x)
    (enc : Encodes (array.mk 9 yw) y) :
    let tagByte := W8 2 + W8 (uint.Z (yw[0]?.getD (W64 0) &&& W64 1))
    ((tagByte :: bigBytes xw).map UInt8.ofBitVec).toArray =
      #[UInt8.ofNat (2 + y%2)] ++ be 66 x := by
  intro tagByte
  have bit := lowBit _ _ enc
  have tag : UInt8.ofBitVec tagByte = UInt8.ofNat (2 + y%2) := by
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofBitVec,tagByte,BitVec.toNat_add,bit,
      show (W8 2).toNat = 2 by decide]
    rfl
  have suffix := bigBytes_eq xw xl
  rw [xval] at suffix
  rw [← suffix,← tag]
  apply Array.toList_inj.mp
  simp

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

theorem wp_compressed (q : point) (s : Triple) (h : PointEncodes q s) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (q @!! point.ty @!! go!"compressed")) (Val #()))
    {{ (out : GoArray w8 67) (ok : Bool), RET (PairV #out #ok); ⌜Compressed s out ok⌝ }} := by
  obtain ⟨hx,hy,hz⟩ := h
  have zero : Encodes (zero_val field) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
  wp_start
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_isInfinity q
  wp_if_destruct
  · iapply HΦ
    ipureintro
    rw [Compressed,ite_eq_left ((hz.equal zero).mp Hif)]
    exact ⟨rfl,rfl⟩
  · have finite := mt (hz.equal zero).mpr Hif
    wp_method_call
    wp_auto
    obtain ⟨⟨xs⟩,⟨ys⟩,⟨zs⟩⟩ := q
    wp_apply wp_point_affine xs ys zs hx.len hy.len hz.len hx.small hy.small hz.small
      as %xv %yv %values
    obtain ⟨xl,yl,xval,yval⟩ := values
    obtain ⟨xw⟩ := xv
    obtain ⟨yw⟩ := yv
    wp_apply readWord y_ptr _ yw (by decide) $$ y as y

    -- The low bit comes from affine y, after dividing by Z.
    let tagByte := W8 2 + W8 (uint.Z (yw[0]?.getD (W64 0) &&& W64 1))
    let dst := slice.mk out_ptr (W64 67) (W64 67)
    ihave bytes := slice_array out_ptr 67 (zero_val (GoArray w8 67)) (by decide) $$ out
    rw [show (zero_val (GoArray w8 67)).arr = List.replicate 67 (zero_val w8) by rfl]
    rw [show arrayIndexRef w8 (sint.Z (W64 0)) out_ptr =
          sliceIndexRef w8 (sint.Z (W64 0)) dst by rfl]
    wp_apply wp_store_slice_index (t := go.byte) dst (sint.Z (W64 0)) (List.replicate 67 (zero_val w8))
      tagByte $$ [bytes] with bytes
    · isplitl [bytes]
      · iexact bytes
      ipureintro
      decide
    rw [show (List.replicate 67 (zero_val w8)).set 0 tagByte =
      tagByte :: List.replicate 66 (zero_val w8) by rfl]
    wp_method_call
    wp_auto
    wp_apply wp_field_bytes xw xl
    have width : (bigBytes xw).length = 66 := by
      have size := congrArg Array.size (bigBytes_eq xw xl)
      simpa [be] using size

    -- Split off the prefix so the copy owns only the 66-byte suffix.
    ihave src := slice_array buf_ptr 66 (array.mk 66 (bigBytes xw)) (by simp [width]) $$ buf
    have limit : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ 67 := by decide
    icases (ownSlice_split_all (W64 1) dst (DFrac.own 1)
      (tagByte :: List.replicate 66 (zero_val w8)) limit).1 $$ bytes with ⟨head,tail⟩
    rw [show (tagByte :: List.replicate 66 (zero_val w8)).drop (sint.nat (W64 1)) =
      List.replicate 66 (zero_val w8) by rfl]
    let dstTail := slice.slice dst w8 (W64 1) (W64 67)
    let source := slice.mk buf_ptr (W64 66) (W64 66)
    rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 1)) out_ptr) (W64 67-W64 1)
      (W64 67-W64 1) = dstTail by rfl,
      show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr) (W64 66-W64 0)
      (W64 66-W64 0) = source by rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0]; rfl]
    wp_apply wp_slice_copy (st := go.SliceType go.byte) dstTail
      (List.replicate 66 (zero_val w8)) source (bigBytes xw) (DFrac.own 1) $$ [$tail $src] as %n ⟨%hn,tail,src⟩
    rw [List.length_replicate,List.take_of_length_le (Nat.le_of_eq width),
      List.drop_of_length_le (by simp [width]),List.append_nil]

    -- Rejoin the slices before Go reads the array by value.
    ihave buf : (dst ↦* (tagByte :: bigBytes xw) : IProp GF) $$ [head tail]
    · iapply (ownSlice_split_all (W64 1) dst (DFrac.own 1) (tagByte :: bigBytes xw) limit).2
      rw [show (tagByte :: bigBytes xw).take (sint.nat (W64 1)) = [tagByte] by rfl,
        show (tagByte :: bigBytes xw).drop (sint.nat (W64 1)) = bigBytes xw by rfl,
        show (tagByte :: List.replicate 66 (zero_val w8)).take (sint.nat (W64 1)) = [tagByte] by rfl]
      iframe
    rw [ownSlice_unseal]
    iunfold ownSliceDef at buf
    icases buf with (nil | ⟨out,_⟩)
    · icases nil with %h
      have e := congrArg (fun s : GoSlice => s.len) h.1
      exact False.elim ((by decide : W64 67 ≠ W64 0) e)
    wp_auto
    rw [show sint.Z dst.len = 67 by rfl]
    iapply HΦ
    ipureintro
    rw [Compressed,ite_eq_right finite]
    refine ⟨rfl,?_⟩
    have ex : Limbs.valOf xs = s.x := hx.eq
    have ey : Limbs.valOf ys = s.y := hy.eq
    have ez : Limbs.valOf zs = s.z := hz.eq
    rw [ex,ez] at xval
    rw [ey,ez] at yval
    exact serialized _ _ xw yw xl xval (Encodes.mod _ _ ⟨yl,yval⟩)

end
end Perennial
