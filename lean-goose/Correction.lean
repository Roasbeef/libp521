import Perennial.Proof.math.bits.Base
import Perennial.Proof.encoding.binary.Base
import Field
import GeneratedProof.github_com.roasbeef.libp521

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.Assumptions]

instance : IsPkgInit (IProp GF) pkg_id.github_com.roasbeef.libp521 :=
  define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg_id.github_com.roasbeef.libp521 :=
  build_get_is_pkg_init_wf

theorem wp_correction (top : w64) (h : top.toNat < 1024) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (@! correction)) (Val #top))
    {{ RET #(BitVec.ofNat 64 (P521.correction top.toNat)); True }} := by
  wp_start
  wp_auto
  have hw : W64 1 - (top >>> W64 9) = BitVec.ofNat 64 (P521.correction top.toNat) :=
    P521.correction_word top h
  rw [hw]
  wp_end

end
end Perennial
