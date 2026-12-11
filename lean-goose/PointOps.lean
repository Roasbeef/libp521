import FieldSub

namespace Perennial
set_option exponentiation.threshold 1024
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- The second addition uses a value receiver returned by the first.
theorem wp_field_triple (a : List w64) (ha : a.length = 9) (hx : Limbs.valOf a < P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! field.ty @!! go!"triple")) (Val #()))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = (3 * Limbs.valOf a)%P521.p⌝ }} := by
  wp_start
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_field_add a a ha ha hx (by omega) as %d %hd
  obtain ⟨ds⟩ := d
  obtain ⟨len,eq⟩ := hd
  have small : Limbs.valOf ds < P521.p := by
    change decodeWords (array.mk 9 ds) < _
    rw [eq]
    exact Nat.mod_lt _ (by decide)
  wp_apply wp_field_add ds a len ha small (by omega) as %r %hr
  iapply HΦ
  ipureintro
  change Limbs.valOf ds = _ at eq
  rw [eq,Nat.mod_add_mod,show Limbs.valOf a + Limbs.valOf a + Limbs.valOf a =
    3 * Limbs.valOf a by omega] at hr
  exact hr

-- Negation preserves X and Z verbatim and reduces the negated Y.
theorem wp_point_neg (x z : GoArray w64 9) (y : List w64)
    (len : y.length = 9) (hy : Limbs.valOf y < P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (point.mk x (array.mk 9 y) z @!! point.ty @!! go!"neg")) (Val #()))
    {{ (r : point), RET #r; ⌜r.x' = x ∧ r.z' = z ∧ r.y'.arr.length = 9 ∧
        decodeWords r.y' = (P521.p - Limbs.valOf y)%P521.p⌝ }} := by
  wp_start
  wp_auto
  let zeros := List.replicate 9 (W64 0)
  rw [show zero_val (GoArray w64 9) = array.mk 9 zeros by rfl]
  wp_apply wp_field_sub zeros y (by rfl) len (by decide) hy as %ny %hn
  iapply HΦ
  ipureintro
  rw [show Limbs.valOf zeros = 0 by rfl,Nat.zero_add] at hn
  exact ⟨rfl,rfl,hn⟩

end
end Perennial
