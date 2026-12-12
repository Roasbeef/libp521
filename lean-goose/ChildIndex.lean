import Expand

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open encoding.binary

set_option maxHeartbeats 4000000

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [package_sem : encoding.binary.Assumptions]

-- The standard library builds a slice literal in high-to-low byte order.
-- The append rule handles both capacity reuse and allocation.
theorem wp_append32 (be : bigEndian) (dst : GoSlice) (xs : List w8) (v : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
      dst ↦* xs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (Val (be @!! bigEndian.ty @!! go!"AppendUint32")) (Val #dst)) (Val #v))
    {{ (out : GoSlice), RET #out;
      out ↦* (xs ++ (u32Le v).reverse) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as ⟨buf,cap⟩
  wp_auto

  wp_apply wp_slice_literal (V := w8) (t := go.byte) _
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨src,-⟩
  rw [u32Le_4]
  wp_apply wp_slice_append (st := go.SliceType go.byte) dst xs _ _ (DFrac.own 1)
    $$ [$buf $cap $src] as %out ⟨buf,cap,-⟩
  iapply HΦ
  iframe

theorem wp_global_append32 (dst : GoSlice) (xs : List w8) (v : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗
      dst ↦* xs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (Val ((globalAddr BigEndian) @!! go.PointerType bigEndian.ty @!!
        go!"AppendUint32")) (Val #dst)) (Val #v))
    {{ (out : GoSlice), RET #out;
      out ↦* (xs ++ (u32Le v).reverse) ∗ ownSliceCap w8 out (DFrac.own 1) }} := by
  wp_start as ⟨buf,cap⟩
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hinit := isInit_access $$ Hpkg
  icases Hinit with ⟨-, #Hbe, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hbe
  wp_apply (wp_load_struct_nofields (V := bigEndian) _ Hnn) as -
  wp_apply wp_append32 _ dst xs v $$ [$buf $cap] as %out ⟨buf,cap⟩
  iapply HΦ
  iframe
end


-- Child indices include the hardened bit and always occupy four bytes.
theorem child_index_bytes (v : w32) :
    transcriptBytes (u32Le v).reverse = P521.Spec.be 4 v.toNat := by
  rw [u32Le_4]
  apply Array.ext
  · simp [transcriptBytes,P521.Spec.be]
  intro i h _
  have bound : i < 4 := by simpa [transcriptBytes] using h
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases cases with h|h|h|h <;> subst i <;> apply UInt8.toNat_inj.mp <;>
    simp [transcriptBytes,P521.Spec.be,uint.Z,W8,Nat.shiftRight_eq_div_pow] <;> omega

end
end Perennial
