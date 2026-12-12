import DecodeValue
import ScalarMul

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 Spec
open encoding.binary

set_option exponentiation.threshold 2048
set_option maxHeartbeats 8000000

-- The buffers start at zero. Each iteration fills one more low word.
private def partialWide (bs : List w8) (k i : Nat) :=
  readLimbs bs k i ++ List.replicate (9-i) (zero_val w64)

private theorem fillWide (bs : List w8) (k i : Nat) (hi : i < 9) :
    (partialWide bs k i).set i (leToU64 ((bs.drop (k-8*i)).take 8).reverse) =
      partialWide bs k (i+1) := by
  simp only [partialWide,readLimbs.eq_2,List.append_assoc,List.singleton_append]
  rw [List.set_append_right i _ (by simp [readLimbs_length]),readLimbs_length,Nat.sub_self,
    show 9-i = (9-(i+1))+1 by omega,List.replicate_succ,List.set_cons_zero]

private theorem padValue (xs : List w64) (m : Nat) :
    Limbs.valOf (xs ++ List.replicate m (zero_val w64)) = Limbs.valOf xs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ',← List.append_assoc,Limbs.snoc,ih,
      show (zero_val w64).toNat = 0 by rfl,Nat.mul_zero,Nat.add_zero]

-- Both pieces fit below the group order, even before reduction.
private theorem wideSplit (bs : List w8) (len : bs.length = 98) (x y : w8)
    (front : bs.take 2 = [x,y]) :
    let lo := partialWide bs 90 8
    let hi := (partialWide bs 26 4).set 4 (W64 (uint.Z (readShort x y)))
    lo.length = 9 ∧ hi.length = 9 ∧ Limbs.valOf lo < n ∧ Limbs.valOf hi < n ∧
      wideValue bs = Limbs.valOf lo + Limbs.valOf hi * 2^512 := by
  let v := W64 (uint.Z (readShort x y))
  have top : (partialWide bs 26 4).set 4 v =
      (readLimbs bs 26 4 ++ [v]) ++ List.replicate 4 (zero_val w64) := by
    rw [partialWide,List.set_append_right 4 _ (by simp [readLimbs_length]),
      readLimbs_length,List.append_assoc]
    rfl
  have lowBound := Limbs.bound (readLimbs bs 90 8)
  have highBound := Limbs.bound (readLimbs bs 26 4 ++ [v])
  simp only [List.length_append,readLimbs_length,List.length_singleton] at lowBound highBound
  dsimp only
  rw [top,partialWide,padValue,padValue]
  refine ⟨by simp [readLimbs_length],by simp [readLimbs_length],
    Nat.lt_trans lowBound (by decide),Nat.lt_trans highBound (by decide),?_⟩
  have low := read_prefix bs 90 8 (by omega) (by decide)
  have high := read_prefix bs 26 4 (by omega) (by decide)
  have cast : v.toNat = (readShort x y).toNat := by simp [v]; omega
  rw [List.take_of_length_le (by omega)] at low
  rw [show 26+8-8*4 = 2 by decide,front] at high
  rw [low,Limbs.snoc,readLimbs_length,cast,short_value,← high,Nat.mul_comm _ (2^512)]
  rfl

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

private abbrev wideSlice (l : Loc) := slice.mk l (W64 98) (W64 98)

variable [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_reduceWide (bs : List w8) (len : bs.length = 98) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! reduceWide)) (Val #(array.mk 98 bs)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧ decodeWords r = wideValue bs % n⌝ }} := by
  wp_start
  wp_auto
  ihave input := slice_array buf_ptr 98 (array.mk 98 bs) (by simp [len]) $$ buf
  ihave HI : (∃ (i : Nat),
      "%Hi" ∷ ⌜i ≤ 8⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "lo" ∷ lo_ptr ↦ array.mk 9 (partialWide bs 90 i) ∗
      "input" ∷ wideSlice buf_ptr ↦* bs) $$ [i lo input]
  · iexists 0
    iframe
    ipureintro
    decide
  wp_for HI
  wp_if_destruct
  · have lt : i < 8 := by word
    have idx : sint.Z (W64 ↑i) = (i : Int) := by word
    have range : 0 ≤ sint.Z (W64 ↑i) ∧ sint.Z (W64 ↑i) < 9 := by word
    let k := W64 90 - W64 8 * W64 ↑i
    have off : sint.nat k = 90-8*i := by unfold k; word
    have bound : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (W64 98) ∧ sint.Z (W64 98) ≤ 98 := by
      unfold k
      word
    rw [ite_eq_left bound]
    wp_auto
    rw [show slice.mk (arrayIndexRef w8 (sint.Z k) buf_ptr) (W64 98-k) (W64 98-k) =
      slice.slice (wideSlice buf_ptr) w8 k (W64 98) by rfl]
    wp_apply wp_readSuffix (wideSlice buf_ptr) bs k _ ⟨bound.1,bound.2.1⟩ off
      (by omega) $$ [$input] as input
    rw [ite_eq_left range]
    wp_apply writeWord lo_ptr _ _ _ range $$ lo as lo
    rw [idx,Int.toNat_natCast,fillWide _ _ _ (by omega)]
    wp_for_post
    iframe
    iexists (i+1)
    rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
    iframe
    ipureintro
    omega
  · have done : i = 8 := by word
    subst i
    ihave HJ : (∃ (i : Nat),
        "%Hj" ∷ ⌜i ≤ 4⌝ ∗
        "i" ∷ i_ptr ↦ W64 i ∗
        "hi" ∷ hi_ptr ↦ array.mk 9 (partialWide bs 26 i) ∗
        "input" ∷ wideSlice buf_ptr ↦* bs) $$ [i hi input]
    · iexists 0
      iframe
      ipureintro
      decide
    wp_for HJ
    wp_if_destruct
    · have lt : i < 4 := by word
      have idx : sint.Z (W64 ↑i) = (i : Int) := by word
      have range : 0 ≤ sint.Z (W64 ↑i) ∧ sint.Z (W64 ↑i) < 9 := by word
      let k := W64 26 - W64 8 * W64 ↑i
      have off : sint.nat k = 26-8*i := by unfold k; word
      have bound : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (W64 98) ∧ sint.Z (W64 98) ≤ 98 := by
        unfold k
        word
      rw [ite_eq_left bound]
      wp_auto
      rw [show slice.mk (arrayIndexRef w8 (sint.Z k) buf_ptr) (W64 98-k) (W64 98-k) =
        slice.slice (wideSlice buf_ptr) w8 k (W64 98) by rfl]
      wp_apply wp_readSuffix (wideSlice buf_ptr) bs k _ ⟨bound.1,bound.2.1⟩ off
        (by omega) $$ [$input] as input
      rw [ite_eq_left range]
      wp_apply writeWord hi_ptr _ _ _ range $$ hi as hi
      rw [idx,Int.toNat_natCast,fillWide _ _ _ (by omega)]
      wp_for_post
      iframe
      iexists (i+1)
      rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
      iframe
      ipureintro
      omega
    · have done : i = 4 := by word
      subst i
      obtain ⟨a,b,rest,eq⟩ : ∃ a b rest, bs = a :: b :: rest := by
        match bs,len with | a::b::rest,_ => exact ⟨_,_,_,rfl⟩
      have limit : 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) ≤ 98 := by decide
      icases (ownSlice_split_all (W64 2) (wideSlice buf_ptr) (DFrac.own 1) bs limit).1
        $$ input with ⟨top,tail⟩
      have frontEq : bs.take (sint.nat (W64 2)) = [a,b] := by rw [eq]; rfl
      rw [frontEq]
      let front := slice.slice (wideSlice buf_ptr) w8 (W64 0) (W64 2)
      rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr) (W64 2 - W64 0)
          (W64 98 - W64 0) = front by rfl]
      wp_apply wp_global_read16 front a b $$ [$top] as top
      wp_apply writeWord hi_ptr (sint.Z (W64 4)) _ _ (by decide) $$ hi as hi
      obtain ⟨lowLen,highLen,lowBound,highBound,value⟩ := wideSplit bs len a b frontEq

      -- Dividing by R modulo n leaves the high part scaled by 2^512.
      wp_apply wp_power1088
      wp_apply wp_mont _ _ highLen words1088_spec.1 highBound as %r %hr
      wp_method_call
      wp_auto
      obtain ⟨xs⟩ := r
      obtain ⟨size,shift⟩ := hr
      change Limbs.valOf xs = _ at shift
      rw [mont_shift] at shift
      have reduced : Limbs.valOf xs < n := shift ▸ Nat.mod_lt _ (by decide)
      wp_apply wp_scalar_add _ xs lowLen size (by omega) as %sum
      iapply HΦ
      ipureintro
      refine ⟨sum.1,sum.2.trans ?_⟩
      rw [value,shift,Nat.add_mod_mod]

-- The public wrapper returns the canonical 66-byte residue.
theorem wp_ReduceWide (bs : List w8) (len : bs.length = 98) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! ReduceWide)) (Val #(array.mk 98 bs)))
    {{ (out : GoArray w8 66), RET #out;
        ⌜(out.arr.map UInt8.ofBitVec).toArray = be 66 (wideValue bs % n)⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_reduceWide bs len as %r %h
  obtain ⟨xs⟩ := r
  wp_apply wp_scalar_bytes xs h.1
  iapply HΦ
  ipureintro
  rw [← h.2]
  exact bigBytes_eq xs h.1

end
end Perennial
