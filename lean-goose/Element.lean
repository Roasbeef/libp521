import Inverse
import PointOps

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 Limbs

set_option exponentiation.threshold 2048

-- Preserve both the value and the preconditions for the next operation.
structure Encodes (a : GoArray w64 9) (x : Nat) : Prop where
  len : a.arr.length = 9
  small : valOf a.arr < p
  eq : valOf a.arr = x

theorem Encodes.mod (a : GoArray w64 9) (x : Nat)
    (h : a.arr.length = 9 ∧ decodeWords a = x%p) : Encodes a (x%p) :=
  ⟨h.1,show decodeWords a < p from h.2 ▸ Nat.mod_lt _ (by decide),h.2⟩

theorem b_encodes : Encodes bWords Spec.coeffB := by
  have h := parameter_values.2.2.2.2
  exact ⟨rfl,show decodeWords bWords < p from h ▸ (by decide : Spec.coeffB < p),h⟩

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_mul_encodes {a b : GoArray w64 9} {x y : Nat}
    (ha : Encodes a x) (hb : Encodes b y) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! field.ty @!! go!"mul")) (Val #b))
    {{ (r : GoArray w64 9), RET #r; ⌜Encodes r ((x*y)%p)⌝ }} := by
  wp_start_folded
  wp_apply wp_field_mul a.arr b.arr ha.len hb.len ha.small hb.small as %r %hr
  iapply HΦ
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_add_encodes {a b : GoArray w64 9} {x y : Nat}
    (ha : Encodes a x) (hb : Encodes b y) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! field.ty @!! go!"add")) (Val #b))
    {{ (r : GoArray w64 9), RET #r; ⌜Encodes r ((x+y)%p)⌝ }} := by
  wp_start_folded
  wp_apply wp_field_add a.arr b.arr ha.len hb.len ha.small (Nat.le_of_lt hb.small) as %r %hr
  iapply HΦ
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_sub_encodes {a b : GoArray w64 9} {x y : Nat}
    (ha : Encodes a x) (hb : Encodes b y) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! field.ty @!! go!"sub")) (Val #b))
    {{ (r : GoArray w64 9), RET #r; ⌜Encodes r ((x+p-y)%p)⌝ }} := by
  wp_start_folded
  wp_apply wp_field_sub a.arr b.arr ha.len hb.len ha.small hb.small as %r %hr
  iapply HΦ
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_triple_encodes {a : GoArray w64 9} {x : Nat} (ha : Encodes a x) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! field.ty @!! go!"triple")) (Val #()))
    {{ (r : GoArray w64 9), RET #r; ⌜Encodes r ((3*x)%p)⌝ }} := by
  wp_start_folded
  wp_apply wp_field_triple a.arr ha.len ha.small as %r %hr
  iapply HΦ
  ipureintro
  rw [ha.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_square_encodes {a : GoArray w64 9} {x : Nat} (ha : Encodes a x) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! field.ty @!! go!"square")) (Val #()))
    {{ (r : GoArray w64 9), RET #r; ⌜Encodes r ((x*x)%p)⌝ }} := by
  wp_start_folded
  wp_apply wp_field_square a.arr ha.len ha.small as %r %hr
  iapply HΦ
  ipureintro
  rw [ha.eq] at hr
  exact Encodes.mod _ _ hr

end
end Perennial
