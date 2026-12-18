import CompactSignature
import GeneratedProof.github_com.roasbeef.libp521.schnorr

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

instance : IsPkgInit (IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr :=
  define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr :=
  build_get_is_pkg_init_wf

theorem wp_signature_bytes (k : Signature) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (k @!! Signature.ty @!! go!"Serialize")) (Val #()))
    {{ (s : GoSlice), RET #s; s ↦* compactBytes k.data'.arr ∗
      ⌜s.len = W64 131 ∧ s.cap = W64 131⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_Compact k.data'.arr
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
    show W64 131 - W64 0 = W64 131 from rfl]
  iapply HΦ
  isplitl [wire]
  · iapply owned_bytes _ 131 (array.mk 131 (compactBytes k.data'.arr)) (by decide)
    iexact wire
  ipureintro
  exact ⟨rfl,rfl⟩

end
end Perennial
