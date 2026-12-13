import FieldSquare

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

private theorem squareStep (x v j : Nat) (eq : v = x^(2^j)%P521.p) :
    (v * v)%P521.p = x^(2^(j+1))%P521.p := by
  rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_two,Nat.mul_mod (x^(2^j)),← eq]

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- Each iteration squares twice and leaves its result in x.
theorem wp_field_squares (a : List w64) (count : Nat) (ha : a.length = 9)
    (hx : Limbs.valOf a < P521.p) (hc : count < 2^63) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! field.ty @!! go!"squares")) (Val #(W64 count)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = (Limbs.valOf a)^(2^count)%P521.p⌝ }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (j m : Nat) (xs : List w64) (t : GoArray w64 9),
      "%Hj" ∷ ⌜j + m = count ∧ xs.length = 9 ∧
        Limbs.valOf xs = (Limbs.valOf a)^(2^j)%P521.p⌝ ∗
      "n" ∷ n_ptr ↦ W64 m ∗
      "x" ∷ x_ptr ↦ array.mk 9 xs ∗
      "tmp" ∷ tmp_ptr ↦ t) $$ [n x tmp]
  · iexists 0,count,a,(zero_val field)
    iframe
    ipureintro
    exact ⟨Nat.zero_add _,ha,by rw [Nat.pow_zero,Nat.pow_one,Nat.mod_eq_of_lt hx]⟩
  wp_for HI
  obtain ⟨hj,len,eq⟩ := Hj
  have small : Limbs.valOf xs < P521.p := eq ▸ Nat.mod_lt _ (by decide)
  have hm : m < 2^63 := by omega
  wp_if_destruct
  · have two : 2 ≤ m := by word
    wp_apply wp_field_squareTo tmp_ptr x_ptr t xs len small $$ [$Hpkg $tmp $x] as ⟨%q,tmp,x,%hq⟩
    obtain ⟨ys⟩ := q
    obtain ⟨ly,ey⟩ := hq
    change Limbs.valOf ys = _ at ey
    have sy : Limbs.valOf ys < P521.p := ey ▸ Nat.mod_lt _ (by decide)
    wp_apply wp_field_squareTo x_ptr tmp_ptr _ ys ly sy $$ [$Hpkg $x $tmp] as ⟨%r,x,tmp,%hr⟩
    obtain ⟨rs⟩ := r
    wp_for_post
    iframe
    iexists (j+2),(m-2),rs,(array.mk 9 ys)
    rw [show W64 (m : Int) - W64 2 = W64 ((m-2 : Nat) : Int) by word]
    iframe
    ipureintro
    refine ⟨by omega,hr.1,?_⟩
    exact hr.2.trans (squareStep _ _ (j+1) (ey.trans (squareStep _ _ j eq)))
  · have tail : m < 2 := by word
    wp_if_destruct
    · have one : m = 1 := by word
      wp_method_call
      wp_auto
      wp_apply wp_field_square xs len small as %r %hr
      iapply HΦ
      ipureintro
      rw [← hj,one]
      exact ⟨hr.1,hr.2.trans (squareStep _ _ j eq)⟩
    · have done : j = count := by word
      subst j
      iapply HΦ
      ipureintro
      exact ⟨len,eq⟩

end
end Perennial
