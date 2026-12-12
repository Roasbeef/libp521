import Frame

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- Bind replaces only the message slice. The returned group's bytes are
-- owned separately from the caller's input, including an empty input.
theorem wp_bind_message (g : SigningGroup) (msg : GoSlice) (xs : List w8) (dq : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      msg ↦*{dq} xs }}
      (App (Val (g @!! SigningGroup.ty @!! go!"Bind")) (Val #msg))
    {{ (out : GoSlice), RET #({g with message' := out} : SigningGroup);
      msg ↦*{dq} xs ∗ out ↦* xs ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as src
  wp_auto
  wp_apply wp_slice_append (st := go.SliceType go.byte) slice.nil [] msg xs dq
    $$ [src] as %out ⟨buf,cap,src⟩
  · iframe
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  iapply HΦ
  iframe

end
end Perennial
