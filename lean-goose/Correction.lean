import Perennial.Proof.sync.atomic.Base
import Perennial.Proof.math.bits.Base
import Perennial.Proof.encoding.binary.Base
import Field
import GeneratedProof.github_com.roasbeef.libp521.internal.curve

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

instance : IsPkgInit (IProp GF) pkg_id.crypto.sha3 :=
  define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg_id.crypto.sha3 :=
  build_get_is_pkg_init_wf

instance : IsPkgInit (IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve :=
  define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve :=
  build_get_is_pkg_init_wf

theorem wp_correction (top : w64) (h : top.toNat < 1024) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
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

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem choose_word (a b bit : w64) (h : bit = 0 ∨ bit = 1) :
    a ^^^ ((a ^^^ b) &&& (W64 0 - bit)) = (if bit = 0 then a else b) := by
  rcases h with rfl | rfl
  · simp [W64]
  · change a ^^^ ((a ^^^ b) &&& BitVec.allOnes 64) = b
    rw [BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem wp_chooseWord (a b bit : w64) (h : bit = 0 ∨ bit = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (App (Val (@! chooseWord)) (Val #a)) (Val #b)) (Val #bit))
    {{ RET #(if bit = 0 then a else b); True }} := by
  wp_start
  wp_auto
  rw [choose_word a b bit h]
  wp_end

end
end Perennial
