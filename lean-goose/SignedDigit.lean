import ScalarBit

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521.Spec

private theorem masked (a : w64) :
    (a &&& W64 31).toNat = a.toNat % 32 := by
  rw [BitVec.toNat_and,show (W64 31).toNat = 2^5 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem within_word (xs : List w64) (i : Nat) (v : w64)
    (hv : xs[i/64]? = some v) (hle : i%64 ≤ 59) :
    ((v >>> (i%64)) &&& W64 31).toNat = decodeWords (array.mk 9 xs) / 2^i % 32 := by
  have dvd : 2^(i%64)*32 ∣ 2^64 := by
    rw [show 32 = 2^5 by decide, ← Nat.pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [masked,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,← limb_at xs _ v hv,
    ← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd,Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.div_add_mod]
  rfl

-- The two shifts leave disjoint bits, so OR coincides with addition.
private theorem join_words (v w : w64) (s : Nat) (hs : s < 64) :
    ((v >>> s ||| w <<< (64-s)) &&& W64 31).toNat =
      (2^64*w.toNat + v.toNat) / 2^s % 32 := by
  have pow : 2^(64-s) * 2^s = 2^64 := by
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have hv : v.toNat / 2^s < 2^(64-s) :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [pow]; exact v.isLt)
  have dvd : 2^5 ∣ 2^64 := by decide
  rw [masked,BitVec.toNat_or,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.or_comm,Nat.mul_comm w.toNat,
    show 32 = 2^5 by decide,Nat.or_mod_two_pow,Nat.mod_mod_of_dvd _ dvd,← Nat.or_mod_two_pow,
    ← Nat.two_pow_add_eq_or_of_lt hv]
  rw [show 2^64*w.toNat = 2^s*(2^(64-s)*w.toNat) by
        rw [← Nat.mul_assoc,Nat.mul_comm (2^s),pow],Nat.mul_add_div (Nat.two_pow_pos _)]

private theorem across_words (xs : List w64) (i : Nat) (v w : w64)
    (hv : xs[i/64]? = some v) (hw : xs[i/64+1]? = some w) :
    ((v >>> (i%64) ||| w <<< (64-i%64)) &&& W64 31).toNat =
      decodeWords (array.mk 9 xs) / 2^i % 32 := by
  have lo := limb_at xs _ v hv
  have up := limb_at xs _ w hw
  rw [Nat.mul_succ,Nat.pow_add,← Nat.div_div_eq_div_mul] at up
  have dvd : 2^(i%64)*32 ∣ 2^128 := by
    rw [show 32 = 2^5 by decide, ← Nat.pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [join_words _ _ _ (by omega),← up,← lo]
  generalize hx : P521.value (xs.map BitVec.toNat) / 2^(64*(i/64)) = x
  have both : 2^64*(x/2^64%2^64) + x%2^64 = x%2^128 := by omega
  rw [both,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd,
    Nat.mod_mul_right_div_self,← hx,Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.div_add_mod]
  rfl

-- There are exactly 32 masked digits and two possible incoming carries.
private theorem recode_words (d c : w64) (k : Nat)
    (hd : d.toNat = k%32) (hc : c.toNat ≤ 1) :
    let b := d >>> W64 4
    (b = 0 ∨ b = 1) ∧
    (if b = 0 then d+c else W64 32-(d+c)) = BitVec.ofNat 64 (magnitude k c.toNat) ∧
    b = BitVec.ofNat 64 (signBit k) := by
  have small : ∀ u : Fin 32, ∀ a : Fin 2,
      let x := BitVec.ofNat 64 u.val
      let y := BitVec.ofNat 64 a.val
      let b := x >>> W64 4
      (b = 0 ∨ b = 1) ∧
      (if b = 0 then x+y else W64 32-(x+y)) =
        BitVec.ofNat 64 (if u.val/16 = 0 then u.val+a.val else 32-(u.val+a.val)) ∧
      b = BitVec.ofNat 64 (u.val/16) := by decide +kernel
  unfold magnitude signBit
  rw [← hd]
  simpa using small ⟨d.toNat,by omega⟩ ⟨c.toNat,by omega⟩

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option maxHeartbeats 1400000

-- The Go function reads from a nine-word scalar at any offset the
-- generator loop can request. Both paths return the magnitude and
-- outgoing carry used by the fixed-base recurrence.
theorem wp_signedDigit (xs : List w64) (i c : w64)
    (hlen : xs.length = 9) (hi : i.toNat < 521) (hc : c.toNat ≤ 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (App (Val (@! signedDigit)) (Val #(array.mk 9 xs))) (Val #i)) (Val #c))
    {{ RET (PairV #(BitVec.ofNat 64 (magnitude (decodeWords (array.mk 9 xs) / 2^i.toNat) c.toNat))
                  #(BitVec.ofNat 64 (signBit (decodeWords (array.mk 9 xs) / 2^i.toNat)))); True }} := by
  wp_start
  wp_auto
  obtain ⟨div,rem⟩ := word_position i hi
  have inside : i.toNat/64 < xs.length := by omega
  obtain ⟨v,hv⟩ : ∃ v, xs[i.toNat/64]? = some v := ⟨_,List.getElem?_eq_getElem inside⟩
  rw [div, ite_eq_left (by omega)]
  icases array_acc (V := w64) k_ptr ((i.toNat/64 : Nat) : Int) _ 9 (array.mk 9 xs)
    v (by omega) (by rw [Int.toNat_natCast]; exact hv) $$ k with ⟨Hword, Hrest⟩
  wp_apply IntoValTyped.wp_load (t := go.uint64) _ _ _ $$ Hword as Hword
  have right : v >>> BitVec.srem i (W64 64) = v >>> (i.toNat%64) := by
    rw [BitVec.ushiftRight_eq',rem]
  wp_if_destruct
  · -- Restore the array after the low load, then open the next cell.
    ispecialize Hrest $$ Hword
    have over : 59 < i.toNat % 64 := by
      simp only [uint.Z,rem,show (W64 59).toNat = 59 by decide] at Hif
      omega
    have next : i.toNat/64+1 < xs.length := by omega
    obtain ⟨w,hw⟩ : ∃ w, xs[i.toNat/64+1]? = some w := ⟨_,List.getElem?_eq_getElem next⟩
    have pos : sint.Z (BitVec.sdiv i (W64 64) + W64 1) = ((i.toNat/64+1 : Nat) : Int) := by
      have h : ∀ j : Fin 521, let t := BitVec.ofNat 64 j.val
          sint.Z (BitVec.sdiv t (W64 64) + W64 1) = ((j.val/64+1 : Nat) : Int) := by decide +kernel
      simpa using h ⟨i.toNat,hi⟩
    rw [pos,ite_eq_left (by omega)]
    icases array_acc (V := w64) k_ptr ((i.toNat/64+1 : Nat) : Int) _ 9
      (array.mk 9 (xs.set ((↑(i.toNat/64) : Int).toNat) v)) w (by omega)
      (by
        simp only [Int.toNat_natCast,List.getElem?_set]
        split
        · omega
        · exact hw) $$ Hrest with ⟨Hnext, _⟩
    wp_apply IntoValTyped.wp_load (t := go.uint64) _ _ _ $$ Hnext as Hnext
    have left : (W64 64 - BitVec.srem i (W64 64)).toNat = 64-i.toNat%64 := by
      rw [BitVec.toNat_sub,rem,show (W64 64).toNat = 64 by decide]
      omega
    rw [right,BitVec.shiftLeft_eq',left]
    obtain ⟨bit,mag,sign⟩ := recode_words _ c _ (across_words xs i.toNat v w hv hw) hc
    wp_apply wp_chooseWord _ _ _ bit
    rw [mag,sign]
    wp_end
  · have le : i.toNat%64 ≤ 59 := by
      simp only [uint.Z,rem,show (W64 59).toNat = 59 by decide] at Hif
      omega
    rw [right]
    obtain ⟨bit,mag,sign⟩ := recode_words _ c _ (within_word xs i.toNat v hv le) hc
    wp_apply wp_chooseWord _ _ _ bit
    rw [mag,sign]
    wp_end

end
end Perennial
