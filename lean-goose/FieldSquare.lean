import Square

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

theorem wp_field_squareTo (z x : Loc) (old : GoArray w64 9)
    (a : List w64) (ha : a.length = 9) (hx : Limbs.valOf a < P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       z ↦ old ∗ x ↦ array.mk 9 a }}
      (App (Val (z @!! go.GoType.PointerType field.ty @!! go!"squareTo")) (Val #x))
    {{ RET #(); ∃ (r : GoArray w64 9), z ↦ r ∗ x ↦ array.mk 9 a ∗
        ⌜r.arr.length = 9 ∧ decodeWords r = (Limbs.valOf a * Limbs.valOf a)%P521.p⌝ }} := by
  wp_start as ⟨Hz,Hx⟩
  wp_auto

  -- Each row is one word shorter. Its final carry store is the
  -- first instruction that does not start by loading x.
  iterate 8
    repeat
      wp_apply readWord x _ _ (by decide) $$ Hx as Hx
      wp_apply readWord x _ _ (by decide) $$ Hx as Hx
      wp_apply readArrayWord 18 t_ptr _ _ (by decide) $$ t as t
      wp_apply wp_wordMac
      wp_apply writeArrayWord 18 t_ptr _ _ _ (by decide) $$ t as t
    wp_apply writeArrayWord 18 t_ptr _ _ _ (by decide) $$ t as t
    simp only [List.replicate_succ,List.replicate_zero,List.set_cons_zero,List.set_cons_succ,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]

  -- Double the cross terms in place.
  iterate 18
    wp_apply readArrayWord 18 t_ptr _ _ (by decide) $$ t as t
    wp_apply readArrayWord 18 t_ptr _ _ (by decide) $$ t as t
    wp_apply wp_add64
    wp_apply writeArrayWord 18 t_ptr _ _ _ (by decide) $$ t as t
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]

  -- Add each 128-bit square in two successive columns.
  iterate 9
    wp_apply readWord x _ _ (by decide) $$ Hx as Hx
    wp_apply readWord x _ _ (by decide) $$ Hx as Hx
    wp_apply math.bits.Mul64.wp_proof
    iterate 2
      wp_apply readArrayWord 18 t_ptr _ _ (by decide) $$ t as t
      wp_apply wp_add64
      wp_apply writeArrayWord 18 t_ptr _ _ _ (by decide) $$ t as t
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]

  have eq := squareWords_eq a ha hx
  have bound := Nat.mul_lt_mul_of_lt_of_lt hx hx
  rw [← eq] at bound
  ihave ht : (t_ptr ↦ array.mk 18 (squareWords a)) $$ [t]
  · generalize stored : array.mk 18 _ = arr
    have words : array.mk 18 (squareWords a) = arr := by
      obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,rfl⟩ := nine a ha
      -- Expose the list spines before comparing the shared carry expressions.
      rw [← stored]
      simp only [squareWords,offDiagonal,squaresOnDiagonal,Limbs.add,accumulate,wordMac,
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

theorem wp_field_square (a : List w64) (ha : a.length = 9) (hx : Limbs.valOf a < P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! field.ty @!! go!"square")) (Val #()))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = (Limbs.valOf a * Limbs.valOf a)%P521.p⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_field_squareTo z_ptr x_ptr _ a ha hx $$ [$Hpkg $z $x] as ⟨%r,z,-,%hr⟩
  iapply HΦ
  ipureintro
  exact hr

end
end Perennial
