import Parameters

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

-- Go indexes with signed ints, even though the scalar limbs are unsigned.
private theorem word_position (i : w64) (hi : i.toNat < 521) :
    sint.Z (BitVec.sdiv i (W64 64)) = (i.toNat/64 : Nat) ∧
    (BitVec.srem i (W64 64)).toNat = i.toNat%64 := by
  have h : ∀ j : Fin 521,
      let w := BitVec.ofNat 64 j.val
      sint.Z (BitVec.sdiv w (W64 64)) = (j.val/64 : Nat) ∧
      (BitVec.srem w (W64 64)).toNat = j.val%64 := by decide +kernel
  simpa using h ⟨i.toNat,hi⟩

-- Dividing by a whole number of limbs discards that many low words.
private theorem limb_at (xs : List w64) (j : Nat) (v : w64)
    (hv : xs[j]? = some v) :
    P521.value (xs.map BitVec.toNat) / 2^(64*j) % 2^64 = v.toNat := by
  induction xs generalizing j with
  | nil => simp at hv
  | cons x xs ih =>
    have hx := x.isLt
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hv
      subst v
      simp only [List.map_cons,P521.value,P521.W,Nat.mul_zero,Nat.pow_zero,Nat.div_one]
      omega
    | succ j =>
      rw [List.map_cons,P521.value,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(64*j)),
        ← Nat.div_div_eq_div_mul]
      have drop (t : Nat) : (x.toNat + P521.W*t)/2^64 = t := by
        unfold P521.W
        omega
      rw [drop]
      exact ih j hv

private theorem digit_at (xs : List w64) (i : Nat) (v : w64)
    (hv : xs[i/64]? = some v) :
    ((v >>> (i%64)) &&& W64 1).toNat = decodeWords (array.mk 9 xs) / 2^i % 2 := by
  have h := limb_at xs (i/64) v hv
  have dvd : 2^(i%64)*2 ∣ 2^64 := by
    rw [← Nat.pow_succ]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,show (W64 1).toNat = 1 by decide,
    Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,← h,← Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ dvd,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,
    ← Nat.pow_add,Nat.div_add_mod]
  rfl

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_scalar_bit (xs : List w64) (i : w64)
    (hlen : xs.length = 9) (hi : i.toNat < 521) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val ((array.mk 9 xs) @!! scalar.ty @!! go!"bit")) (Val #i))
    {{ RET #(BitVec.ofNat 64 (decodeWords (array.mk 9 xs) / 2^i.toNat % 2)); True }} := by
  wp_start
  wp_auto
  obtain ⟨div,rem⟩ := word_position i hi
  have inside : i.toNat/64 < xs.length := by omega
  obtain ⟨v,hv⟩ : ∃ v, xs[i.toNat/64]? = some v := ⟨_,List.getElem?_eq_getElem inside⟩
  rw [div, ite_eq_left (by omega)]
  icases array_acc (V := w64) a_ptr ((i.toNat/64 : Nat) : Int) _ 9 (array.mk 9 xs)
    v (by omega) (by rw [Int.toNat_natCast]; exact hv) $$ a with ⟨Hword, Hrest⟩
  wp_apply IntoValTyped.wp_load (t := go.uint64) _ _ _ $$ Hword as Hword
  rw [BitVec.ushiftRight_eq', rem, ← digit_at xs i.toNat v hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  wp_end

end
end Perennial
