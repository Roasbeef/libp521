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

-- Keep the seven excess bits. The low part need not be canonical,
-- but it is below 2^521 and a single correction will suffice.
private theorem wideSplit (bs : List w8) (x y : w8) (rest : List w8)
    (eq : bs = x :: y :: rest) (len : bs.length = 66) :
    let top := W64 (uint.Z (readShort x y))
    let h := top >>> W64 9
    let lo := (partialWide bs 58 8).set 8 (top &&& W64 511)
    lo.length = 9 ∧ h.toNat < 128 ∧ Limbs.valOf lo < 2^521 ∧
      wideValue bs = Limbs.valOf lo + h.toNat * 2^521 := by
  intro top h lo
  have size := readLimbs_length bs 58 8
  have low : lo = readLimbs bs 58 8 ++ [top &&& W64 511] := by
    unfold lo
    rw [partialWide, List.set_append_right _ _ (by omega),size]
    rfl
  have value : Limbs.valOf (readLimbs bs 58 8 ++ [top]) = wideValue bs := by
    rw [eq]
    exact read_value x y rest (by simp [eq] at len; omega)
  have bound := Limbs.bound (readLimbs bs 58 8)
  have small : top.toNat < 2^16 := by
    have := (readShort x y).isLt
    simp [top] <;> omega
  rw [size] at bound
  rw [Limbs.snoc,size] at value
  rw [low, List.length_append, size, Limbs.snoc, size, BitVec.toNat_and,
    show (W64 511).toNat = 2^9-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    show h = top >>> W64 9 by rfl, BitVec.ushiftRight_eq',BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,show (W64 9).toNat = 9 by decide]
  unfold W at *
  exact ⟨rfl,by omega,by omega,by omega⟩

-- Each mac passes its upper word to the next limb. Since the entire
-- product is below 2^266 the carry out of the fifth word is zero.
private theorem folded (h a b c d e u v w x y : w64) (small : h.toNat < 128)
    (ha : a.toNat + 2^64 * u.toNat = 0x449048e16ec79bf7 * h.toNat + 0 + 0)
    (hb : b.toNat + 2^64 * v.toNat = 0xc44a36477663b851 * h.toNat + 0 + u.toNat)
    (hc : c.toNat + 2^64 * w.toNat = 0x8033feb708f65a2f * h.toNat + 0 + v.toNat)
    (hd : d.toNat + 2^64 * x.toNat = 0xae79787c40d06994 * h.toNat + 0 + w.toNat)
    (he : e.toNat + 2^64 * y.toNat = 5 * h.toNat + 0 + x.toNat) :
    Limbs.valOf [a,b,c,d,e,zero_val w64,zero_val w64,zero_val w64,zero_val w64] = h.toNat * Limbs.valOf words521 := by
  rw [words521_spec.2]
  change a.toNat + 2^64 * (b.toNat + 2^64 * (c.toNat + 2^64 * (d.toNat + 2^64 *
    (e.toNat + 2^64 * 0)))) = h.toNat * (2^521 % n)
  unfold n
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

private abbrev wideSlice (l : Loc) := slice.mk l (W64 66) (W64 66)

variable [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- The two Go loops read the same low limbs. Only reduceWide folds
-- the seven high bits back into the result.
private theorem wp_draw (mask : Bool) (bs : List w8) (len : bs.length = 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (if mask then Val (@! maskedScalar) else Val (@! reduceWide)) (Val #(array.mk 66 bs)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
      decodeWords r = (if mask then wideValue bs % 2^521 else wideValue bs) % n⌝ }} := by
  cases mask <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals
    wp_start
    wp_auto
    ihave input := slice_array buf_ptr 66 (array.mk 66 bs) (by simp [len]) $$ buf
    ihave HI : (∃ (i : Nat),
        "%Hi" ∷ ⌜i ≤ 8⌝ ∗
        "i" ∷ i_ptr ↦ W64 i ∗
        "lo" ∷ lo_ptr ↦ array.mk 9 (partialWide bs 58 i) ∗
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
      let k := W64 58 - W64 8 * W64 ↑i
      have off : sint.nat k = 58-8*i := by unfold k; word
      have bound : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 66 := by
        unfold k
        word
      rw [ite_eq_left bound]
      wp_auto
      rw [show slice.mk (arrayIndexRef w8 (sint.Z k) buf_ptr) (W64 66-k) (W64 66-k) =
        slice.slice (wideSlice buf_ptr) w8 k (W64 66) by rfl]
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
    have done : i = 8 := by word
    subst i
    obtain ⟨a,b,rest,eq⟩ : ∃ a b rest, bs = a :: b :: rest := by
      match bs,len with | a::b::rest,_ => exact ⟨_,_,_,rfl⟩
    have limit : 0 ≤ sint.Z (W64 2) ∧ sint.Z (W64 2) ≤ 66 := by decide
    icases (ownSlice_split_all (W64 2) (wideSlice buf_ptr) (DFrac.own 1) bs limit).1
      $$ input with ⟨top,tail⟩
    have frontEq : bs.take (sint.nat (W64 2)) = [a,b] := by rw [eq]; rfl
    rw [frontEq]
    let front := slice.slice (wideSlice buf_ptr) w8 (W64 0) (W64 2)
    rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr) (W64 2 - W64 0)
        (W64 66 - W64 0) = front by rfl]
    wp_apply wp_global_read16 front a b $$ [$top] as top
    wp_apply writeWord lo_ptr (sint.Z (W64 8)) _ _ (by decide) $$ lo as lo
    let top := W64 (uint.Z (readShort a b))
    let lows := (partialWide bs 58 8).set 8 (top &&& W64 511)
    obtain ⟨size,small,low,value⟩ := wideSplit bs a b rest eq len
  · wp_apply wp_power521
    wp_apply readWord gap_ptr (sint.Z (W64 0)) _ (by decide) $$ gap as gap
    wp_apply wp_mac as %u0 %w0 %step0
    wp_apply writeWord fold_ptr (sint.Z (W64 0)) _ _ (by decide) $$ fold as fold
    wp_apply readWord gap_ptr (sint.Z (W64 1)) _ (by decide) $$ gap as gap
    wp_apply wp_mac as %u1 %w1 %step1
    wp_apply writeWord fold_ptr (sint.Z (W64 1)) _ _ (by decide) $$ fold as fold
    wp_apply readWord gap_ptr (sint.Z (W64 2)) _ (by decide) $$ gap as gap
    wp_apply wp_mac as %u2 %w2 %step2
    wp_apply writeWord fold_ptr (sint.Z (W64 2)) _ _ (by decide) $$ fold as fold
    wp_apply readWord gap_ptr (sint.Z (W64 3)) _ (by decide) $$ gap as gap
    wp_apply wp_mac as %u3 %w3 %step3
    wp_apply writeWord fold_ptr (sint.Z (W64 3)) _ _ (by decide) $$ fold as fold
    wp_apply readWord gap_ptr (sint.Z (W64 4)) _ (by decide) $$ gap as gap
    wp_apply wp_mac as %u4 %w4 %step4
    wp_apply writeWord fold_ptr (sint.Z (W64 4)) _ _ (by decide) $$ fold as fold
    wp_method_call
    wp_auto
    let h := top >>> W64 9
    let product := [w0,w1,w2,w3,w4,zero_val w64,zero_val w64,zero_val w64,zero_val w64]
    have exactFold : Limbs.valOf product = h.toNat * Limbs.valOf words521 :=
      folded h _ _ _ _ _ u0 u1 u2 u3 u4 small step0 step1 step2 step3 step4
    have bound : Limbs.valOf lows + Limbs.valOf product < 2*n := by
      rw [exactFold,words521_spec.2]
      change Limbs.valOf lows < 2^521 at low
      change h.toNat < 128 at small
      unfold n
      omega
    rw [show (((((List.replicate 9 (zero_val w64)).set 0 w0).set 1 w1).set 2 w2).set 3 w3).set 4 w4 =
      product by rfl]
    wp_apply wp_scalar_add _ _ size rfl bound as %sum
    iapply HΦ
    ipureintro
    refine ⟨sum.1,sum.2.trans ?_⟩
    rw [exactFold,fold_shift]
    exact congrArg (· % n) value.symm
  · wp_method_call
    wp_auto
    rw [show zero_val (GoArray w64 9) = array.mk 9 (List.replicate 9 (W64 0)) by rfl]
    have zero : Limbs.valOf (List.replicate 9 (W64 0)) = 0 := by rfl
    have bound : Limbs.valOf lows + Limbs.valOf (List.replicate 9 (W64 0)) < 2*n := by
      change Limbs.valOf lows < 2^521 at low
      rw [zero]
      unfold n
      omega
    wp_apply wp_scalar_add _ _ size rfl bound as %sum
    iapply HΦ
    ipureintro
    refine ⟨sum.1,sum.2.trans ?_⟩
    rw [zero,Nat.add_zero,value,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt low]

theorem wp_reduceWide (bs : List w8) (len : bs.length = 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! reduceWide)) (Val #(array.mk 66 bs)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧ decodeWords r = wideValue bs % n⌝ }} := by
  exact wp_draw false bs len

theorem wp_maskedScalar (bs : List w8) (len : bs.length = 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! maskedScalar)) (Val #(array.mk 66 bs)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧ decodeWords r = wideValue bs % 2^521 % n⌝ }} := by
  exact wp_draw true bs len

-- The public wrapper returns the canonical 66-byte residue.
theorem wp_ReduceWide (bs : List w8) (len : bs.length = 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! ReduceWide)) (Val #(array.mk 66 bs)))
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

-- The masked wrapper encodes the reduced low 521 bits.
theorem wp_MaskedScalar (bs : List w8) (len : bs.length = 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! MaskedScalar)) (Val #(array.mk 66 bs)))
    {{ (out : GoArray w8 66), RET #out;
        ⌜(out.arr.map UInt8.ofBitVec).toArray = be 66 (wideValue bs % 2^521 % n)⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_maskedScalar bs len as %r %h
  obtain ⟨xs⟩ := r
  wp_apply wp_scalar_bytes xs h.1
  iapply HΦ
  ipureintro
  rw [← h.2]
  exact bigBytes_eq xs h.1

-- A 32-byte challenge fills four little-endian words. The other
-- five words remain zero, so the full result fits below the order.
private abbrev challengeSlice (l : Loc) := slice.mk l (W64 32) (W64 32)

theorem wp_decodeChallenge (bs : List w8) (len : bs.length = 32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! decodeChallenge)) (Val #(array.mk 32 bs)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧ decodeWords r = wideValue bs % 2^256⌝ }} := by
  wp_start
  wp_auto
  ihave input := slice_array buf_ptr 32 (array.mk 32 bs) (by simp [len]) $$ buf
  ihave HI : (∃ (i : Nat),
      "%Hi" ∷ ⌜i ≤ 4⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "lo" ∷ lo_ptr ↦ array.mk 9 (partialWide bs 24 i) ∗
      "input" ∷ challengeSlice buf_ptr ↦* bs) $$ [i lo input]
  · iexists 0
    iframe
    ipureintro
    decide
  wp_for HI
  wp_if_destruct
  · have lt : i < 4 := by word
    have idx : sint.Z (W64 ↑i) = (i : Int) := by word
    have range : 0 ≤ sint.Z (W64 ↑i) ∧ sint.Z (W64 ↑i) < 9 := by word
    let k := W64 24 - W64 8 * W64 ↑i
    have off : sint.nat k = 24-8*i := by unfold k; word
    have bound : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (W64 32) ∧ sint.Z (W64 32) ≤ 32 := by
      unfold k
      word
    rw [ite_eq_left bound]
    wp_auto
    rw [show slice.mk (arrayIndexRef w8 (sint.Z k) buf_ptr) (W64 32-k) (W64 32-k) =
      slice.slice (challengeSlice buf_ptr) w8 k (W64 32) by rfl]
    wp_apply wp_readSuffix (challengeSlice buf_ptr) bs k _ ⟨bound.1,bound.2.1⟩ off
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
  · have done : i = 4 := by word
    subst i

    iapply HΦ
    ipureintro
    have read := read_prefix bs 24 4 (by omega) (by decide)
    rw [List.take_of_length_le (by omega)] at read
    have x : wideValue bs = Limbs.valOf (readLimbs bs 24 4) := by
      simpa only [show 24+8-8*4 = 0 by decide,List.take_zero,
        show wideValue [] = 0 by rfl,Nat.mul_zero,Nat.add_zero] using read
    have small := Limbs.bound (readLimbs bs 24 4)
    rw [readLimbs_length] at small
    have z (xs : List w64) : Limbs.valOf (xs ++ List.replicate 5 (zero_val w64)) =
        Limbs.valOf xs := by
      induction xs with
      | nil => rfl
      | cons w xs ih =>
        change w.toNat + W * Limbs.valOf (xs ++ List.replicate 5 (zero_val w64)) =
          w.toNat + W * Limbs.valOf xs
        rw [ih]
    refine ⟨by simp [partialWide,readLimbs_length],?_⟩
    rw [x,Nat.mod_eq_of_lt (show Limbs.valOf (readLimbs bs 24 4) < 2^256 from small)]
    exact z _

end
end Perennial
