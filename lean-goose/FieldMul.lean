import Product

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

theorem wp_field_mulTo (z x y : Loc) (old : GoArray w64 9)
    (a b : List w64) (ha : a.length = 9) (hb : b.length = 9)
    (hx : Limbs.valOf a < P521.p) (hy : Limbs.valOf b < P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       z ↦ old ∗ x ↦ array.mk 9 a ∗ y ↦ array.mk 9 b }}
      (App (App (Val (z @!! go.GoType.PointerType field.ty @!! go!"mulTo")) (Val #x)) (Val #y))
    {{ RET #(); ∃ (r : GoArray w64 9), z ↦ r ∗ x ↦ array.mk 9 a ∗ y ↦ array.mk 9 b ∗
        ⌜r.arr.length = 9 ∧ decodeWords r = (Limbs.valOf a * Limbs.valOf b)%P521.p⌝ }} := by
  wp_start as ⟨Hz,Hx,Hy⟩
  wp_auto

  -- Each generated row consumes all nine multiplier limbs. The last
  -- store copies the carry into the next untouched slot.
  iterate 9
    iterate 9
      wp_apply readWord x _ _ (by decide) $$ Hx as Hx
      wp_apply readWord y _ _ (by decide) $$ Hy as Hy
      wp_apply readArrayWord 18 t_ptr _ _ (by decide) $$ t as t
      wp_apply wp_wordMac
      wp_apply writeArrayWord 18 t_ptr _ _ _ (by decide) $$ t as t
    wp_apply writeArrayWord 18 t_ptr _ _ _ (by decide) $$ t as t
    simp only [List.replicate_succ,List.replicate_zero,List.set_cons_zero,List.set_cons_succ,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]

  have eq : Limbs.valOf (rows a b (List.replicate 9 0)) = Limbs.valOf a * Limbs.valOf b := by
    rw [rows_eq _ _ _ (by simp [hb]),show Limbs.valOf (List.replicate 9 0) = 0 by rfl,
      Nat.add_zero]
  have bound := Nat.mul_lt_mul_of_lt_of_lt hx hy
  rw [← eq] at bound
  ihave ht : (t_ptr ↦ array.mk 18 (rows a b (List.replicate 9 0))) $$ [t]
  · generalize stored : array.mk 18 _ = arr
    have words : array.mk 18 (rows a b (List.replicate 9 0)) = arr := by
      obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,rfl⟩ := nine a ha
      obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,rfl⟩ := nine b hb
      -- Expose the list spines before comparing the shared carry expressions.
      rw [← stored]
      simp only [rows,accumulate,wordMac,
        List.replicate_succ,List.replicate_zero,List.headD_cons,List.tail_cons,
        List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
      rfl
    rw [words]
    iexact t
  wp_apply wp_reduce z t_ptr old _ bound $$ [$Hpkg $Hz $ht] as ⟨%r,Hz,-,%hr⟩
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [eq] at hr
  exact hr

theorem wp_field_mul (a b : List w64) (ha : a.length = 9) (hb : b.length = 9)
    (hx : Limbs.valOf a < P521.p) (hy : Limbs.valOf b < P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! field.ty @!! go!"mul")) (Val #(array.mk 9 b)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = (Limbs.valOf a * Limbs.valOf b)%P521.p⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_field_mulTo z_ptr x_ptr y_ptr _ a b ha hb hx hy $$ [$Hpkg $z $x $y] as ⟨%r,z,-,-,%hr⟩
  iapply HΦ
  ipureintro
  exact hr

end
end Perennial
