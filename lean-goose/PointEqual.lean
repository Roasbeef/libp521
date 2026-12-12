import PointAdd
import DecodeValue

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521

theorem Encodes.equal {a b : GoArray w64 9} {x y : Nat}
    (ha : Encodes a x) (hb : Encodes b y) : a = b ↔ x = y := by
  rw [← ha.eq,← hb.eq]
  constructor
  · intro h
    rw [h]
  · intro h
    have eq := unique_words _ _ (ha.len.trans hb.len.symm) h
    obtain ⟨xs⟩ := a
    obtain ⟨ys⟩ := b
    exact congrArg (array.mk 9) eq

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

-- The implementation only compares the second pair if the first
-- pair matches. This contract describes the result for all triples
-- of canonical field elements, including the infinity encoding.
theorem wp_point_equal (a b : point) (s t : Spec.Triple)
    (ha : PointEncodes a s) (hb : PointEncodes b t) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! point.ty @!! go!"equal")) (Val #b))
    {{ RET #(decide (Spec.Triple.mul s.x t.z = Spec.Triple.mul t.x s.z ∧
        Spec.Triple.mul s.y t.z = Spec.Triple.mul t.y s.z)); True }} := by
  obtain ⟨hax,hay,haz⟩ := ha
  obtain ⟨hbx,hby,hbz⟩ := hb
  wp_start
  wp_auto
  iStructNamed p
  irename x => px
  irename y => py
  irename z => pz
  iStructNamed q
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hax hbz as %u %hu
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hbx haz as %v %hv
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable (t := field.ty) (V := field) u v)
  wp_auto
  clear this
  wp_if_destruct
  · have hx := (hu.equal hv).mp Hif
    wp_method_call
    wp_auto
    wp_apply wp_mul_encodes hay hbz as %w %hw
    wp_method_call
    wp_auto
    wp_apply wp_mul_encodes hby haz as %z %hz
    haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable (t := field.ty) (V := field) w z)
    wp_auto
    simp only [Spec.Triple.mul,hx,_root_.true_and,hw.equal hz]
    wp_end
  · have hx := mt (hu.equal hv).mpr Hif
    simp only [Spec.Triple.mul,hx,_root_.false_and,decide_false]
    wp_end

end
end Perennial
