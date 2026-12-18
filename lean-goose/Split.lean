import HashScalar
import ChainCode

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521
open github_com.roasbeef.libp521.bip32
set_option exponentiation.threshold 2048
set_option maxHeartbeats 5000000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.bip32.Assumptions]

theorem wp_split (pr : Profile) (sp : Spec.Profile) (purpose : GoString)
    (label : String) (parts : GoSlice) (sls : List GoSlice) (fields : List (List w8))
    (dq dq' : DFrac) (hlen : sls.length = fields.length)
    (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (htag : transcriptBytes purpose = Spec.text label)
    (primitive : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 130))
    (convert64 : SliceArraySpec (GF := GF) 64)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 ∗
      parts ↦*{dq} sls ∗ ([∗list] p ∈ sls.zip fields, p.1 ↦*{dq'} p.2) }}
      (App (App (App (Val (@! github_com.roasbeef.libp521.bip32.split)) (Val #pr))
        (Val #purpose)) (Val #parts))
    {{ (scalarBytes : GoArray w8 66) (chain : GoArray w8 64), RET (PairV #scalarBytes #chain);
      parts ↦*{dq} sls ∗ ([∗list] p ∈ sls.zip fields, p.1 ↦*{dq'} p.2) ∗
      ⌜let node := Spec.split sp label (fields.map transcriptBytes);
        transcriptBytes scalarBytes.arr = Spec.be 66 node.1 ∧
        transcriptBytes chain.arr = node.2⌝ }} := by
  wp_start as ⟨headers,inputs⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_expand pr sp (W64 130) purpose label parts sls fields dq dq'
    hlen (by decide) hid htag primitive $$ [$headers $inputs] as %out ⟨headers,inputs,result⟩
  icases result with ⟨%bs,bytes,cap,%h⟩
  have len : bs.length = 130 := h.1
  ihave %dims := ownSlice_len _ _ _ $$ bytes
  have full : out.len = W64 130 := by word
  ihave %fits := ownSliceCap_wf _ _ $$ cap

  -- Both slices come from one expansion. Only the first goes through
  -- masking and reduction, and neither conversion reads spare capacity.
  icases (ownSlice_split_all (W64 66) out (DFrac.own 1) bs (by word)).1 $$ bytes
    with ⟨left,right⟩
  have ln : (bs.take 66).length = 66 := by simp [len]
  have rn : (bs.drop 66).length = 64 := by simp [len]
  rw [show sint.nat (W64 66) = 66 by rfl, ite_eq_left (by word)]
  wp_apply convert66 _ _ (DFrac.own 1) ln $$ left as left
  wp_apply wp_MaskedScalar _ ln as %encoded %enc
  rw [ite_eq_left (by word)]
  wp_apply convert64 _ _ (DFrac.own 1) rn $$ right as right
  iapply HΦ
  iframe
  ipureintro
  have buf : transcriptBytes bs = Spec.derive sp 130 label (fields.map transcriptBytes) := h.2
  simp only [Spec.split,← buf]
  constructor
  · rw [show transcriptBytes encoded.arr = _ from enc]
    unfold wideValue transcriptBytes
    simp
  · unfold transcriptBytes
    simp
    exact (List.take_of_length_le (by simp [len])).symm

end
end Perennial
