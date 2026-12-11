import FieldSquare

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

-- Count completed calls to square. An input count of zero returns
-- the original value without touching its limbs.
theorem wp_field_squares (a : List w64) (count : Nat) (ha : a.length = 9)
    (hx : Limbs.valOf a < P521.p) (hc : count < 2^63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! field.ty @!! go!"squares")) (Val #(W64 count)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = (Limbs.valOf a)^(2^count)%P521.p⌝ }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (j : Nat) (xs : List w64),
      "%Hj" ∷ ⌜j ≤ count ∧ xs.length = 9 ∧
        Limbs.valOf xs = (Limbs.valOf a)^(2^j)%P521.p⌝ ∗
      "i" ∷ i_ptr ↦ W64 j ∗
      "x" ∷ x_ptr ↦ array.mk 9 xs) $$ [i x]
  · iexists 0,a
    iframe
    ipureintro
    exact ⟨Nat.zero_le _,ha,by rw [Nat.pow_zero,Nat.pow_one,Nat.mod_eq_of_lt hx]⟩
  wp_for HI
  obtain ⟨hj,len,eq⟩ := Hj
  wp_if_destruct
  · have small : Limbs.valOf xs < P521.p := eq ▸ Nat.mod_lt _ (by decide)
    wp_method_call
    wp_auto
    wp_apply wp_field_square xs len small as %r %hr
    obtain ⟨rs⟩ := r
    wp_for_post
    iframe
    iexists (j+1),rs
    rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word]
    iframe
    ipureintro
    refine ⟨by word,hr.1,?_⟩
    rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_two,Nat.mul_mod,← eq]
    exact hr.2
  · have done : j = count := by word
    subst j
    iapply HΦ
    ipureintro
    exact ⟨len,eq⟩

end
end Perennial
