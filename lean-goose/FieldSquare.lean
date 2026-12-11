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

theorem wp_field_square (a : List w64) (ha : a.length = 9) (hx : Limbs.valOf a < P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! field.ty @!! go!"square")) (Val #()))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = (Limbs.valOf a * Limbs.valOf a)%P521.p⌝ }} := by
  wp_start
  wp_auto

  -- Each row is one word shorter. Its final carry store is the
  -- first instruction that does not start by loading x.
  iterate 8
    repeat
      wp_apply readWord x_ptr _ _ (by decide) $$ x as x
      wp_apply readWord x_ptr _ _ (by decide) $$ x as x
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
    wp_apply readWord x_ptr _ _ (by decide) $$ x as x
    wp_apply readWord x_ptr _ _ (by decide) $$ x as x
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
  wp_apply wp_reduce t_ptr _ bound $$ [$Hpkg $ht] as %r ⟨-,%hr⟩
  iapply HΦ
  ipureintro
  rw [eq] at hr
  exact hr

end
end Perennial
