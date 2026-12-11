import ScalarOps

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521.Spec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000

-- After consuming the high bits the accumulator is the product with
-- the unprocessed low bits removed from the multiplier.
private theorem step (a b j z : Nat) (hz : z = a*(b/2^(j+1))%n) :
    (if BitVec.ofNat 64 (b/2^j%2) = 0 then (z+z)%n else ((z+z)%n+a)%n) =
      a*(b/2^j)%n := by
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul] at hz
  generalize b/2^j = t at *
  have split : a*t = a*(t/2)+a*(t/2)+a*(t%2) := by
    rw [← Nat.mul_add,← Nat.mul_add,show t/2+t/2+t%2 = t by omega]
  rw [split,hz,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_add_mod]
  have bit : t%2 = 0 ∨ t%2 = 1 := by omega
  rcases bit with h | h <;> simp [h]

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_scalar_mul (a b : List w64) (ha : a.length = 9) (hb : b.length = 9)
    (hx : Limbs.valOf a < n) (hy : Limbs.valOf b < n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! scalar.ty @!! go!"mul")) (Val #(array.mk 9 b)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = Limbs.valOf a * Limbs.valOf b % n⌝ }} := by
  wp_start
  wp_auto

  -- Count the bits left with a natural number. The Go index is one
  -- less, reaching negative one exactly when this count reaches zero.
  ihave HI : (∃ (j : Nat) (xs : List w64),
      "%Hj" ∷ ⌜j ≤ 521 ∧ xs.length = 9 ∧
        Limbs.valOf xs = Limbs.valOf a * (Limbs.valOf b / 2^j) % n⌝ ∗
      "i" ∷ i_ptr ↦ W64 ((j : Int) - 1) ∗
      "z" ∷ z_ptr ↦ array.mk 9 xs) $$ [i z]
  · iexists 521, (List.replicate 9 (zero_val w64))
    rw [show W64 ((521 : Nat) - (1 : Int)) = W64 520 by rfl,
        show zero_val (GoArray w64 9) = array.mk 9 (List.replicate 9 (zero_val w64)) by rfl]
    iframe
    ipureintro
    have h : Limbs.valOf b < 2^521 := Nat.lt_trans hy (by decide)
    rw [Nat.div_eq_of_lt h,Nat.mul_zero,Nat.zero_mod]
    exact ⟨by decide,rfl,rfl⟩
  wp_for HI
  obtain ⟨maxj,len,hz⟩ := Hj
  wp_if_destruct
  · have pos : 0 < j := by word
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have small : Limbs.valOf xs < n := hz ▸ Nat.mod_lt _ (by decide)

    -- Compute both candidates before selecting with the next bit.
    wp_method_call
    wp_auto
    wp_apply wp_scalar_add xs xs len len (by omega) as %hd
    wp_method_call
    wp_auto
    let d := Limbs.scalarAdd xs xs
    have reduced : Limbs.valOf d < n := hd.2 ▸ Nat.mod_lt _ (by decide)
    wp_apply wp_scalar_add d a hd.1 ha (by omega) as %he
    wp_method_call
    wp_auto
    rw [show W64 (↑(j+1 : Nat) - 1) = W64 ↑j by word]
    have idx : (W64 ↑j).toNat = j := by word
    wp_apply wp_scalar_bit b (W64 ↑j) hb (by omega)
    wp_method_call
    wp_auto
    rw [idx]
    have digit : BitVec.ofNat 64 (decodeWords (array.mk 9 b) / 2^j % 2) = 0 ∨
        BitVec.ofNat 64 (decodeWords (array.mk 9 b) / 2^j % 2) = 1 := by
      generalize decodeWords (array.mk 9 b) / 2^j = u
      have bits : u%2 = 0 ∨ u%2 = 1 := by omega
      rcases bits with h | h <;> rw [h] <;> decide
    wp_apply wp_scalar_choose _ _ _ hd.1 he.1 digit

    wp_for_post
    iframe
    iexists j, _
    rw [show W64 (↑j) - W64 1 = W64 (↑j - 1) by word]
    iframe
    ipureintro
    have next := step (Limbs.valOf a) (Limbs.valOf b) j _ hz
    rw [show decodeWords (array.mk 9 b) = Limbs.valOf b by rfl]
    refine ⟨by omega,?_⟩
    split <;> rename_i h
    · rw [ite_eq_left h] at next
      exact ⟨hd.1,hd.2.trans next⟩
    · rw [ite_eq_right h] at next
      refine ⟨he.1,he.2.trans ?_⟩
      rw [show Limbs.valOf d = _ from hd.2]
      exact next
  · have done : j = 0 := by word
    subst j
    iapply HΦ
    ipureintro
    exact ⟨len,by simpa [decodeWords,Limbs.valOf] using hz⟩

end
end Perennial
