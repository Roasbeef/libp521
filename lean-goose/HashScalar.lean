import Expand
import Wide

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521
set_option maxHeartbeats 5000000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- This is an open Go semantics premise. It only covers exact-length
-- slices, and leaves the caller's source unchanged after the copy.
abbrev SliceArraySpec (width : Nat) : Prop :=
  ∀ (sl : GoSlice) (bs : List w8) (dq : DFrac), bs.length = width →
    {{ (sl ↦*{dq} bs : IProp GF) }}
      (App (Val (GoInstruction (Convert (go.SliceType go.byte)
        (go.ArrayType width go.byte)))) (Val #sl))
    {{ RET #(array.mk width bs); sl ↦*{dq} bs }}

theorem wp_hashScalar (pr : Profile) (sp : Spec.Profile) (purpose : GoString)
    (label : String) (parts : GoSlice) (sls : List GoSlice) (fields : List (List w8))
    (dq dq' : DFrac) (hlen : sls.length = fields.length)
    (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (htag : transcriptBytes purpose = Spec.text label)
    (primitive : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 66))
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      parts ↦*{dq} sls ∗ ([∗list] p ∈ sls.zip fields, p.1 ↦*{dq'} p.2) }}
      (App (App (Val (pr @!! Profile.ty @!! go!"hashScalar")) (Val #purpose)) (Val #parts))
    {{ (out : GoArray w64 9), RET #out;
      parts ↦*{dq} sls ∗ ([∗list] p ∈ sls.zip fields, p.1 ↦*{dq'} p.2) ∗
      ⌜out.arr.length = 9 ∧ decodeWords out =
        Spec.hash sp label (fields.map transcriptBytes)⌝ }} := by
  wp_start as ⟨headers,inputs⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_expand pr sp (W64 66) purpose label parts sls fields dq dq'
    hlen (by decide) hid htag primitive $$ [$headers $inputs] as %out ⟨headers,inputs,result⟩
  icases result with ⟨%bs,bytes,cap,%h⟩
  have len : bs.length = 66 := h.1
  wp_apply convert66 out bs (DFrac.own 1) len $$ bytes as bytes
  wp_apply wp_maskedScalar bs len as %z %hz
  iapply HΦ
  iframe
  ipureintro
  refine ⟨hz.1,?_⟩
  rw [hz.2]
  change Spec.num (transcriptBytes bs) % 2^521 % Spec.n = _
  rw [h.2]
  rfl

end
end Perennial
