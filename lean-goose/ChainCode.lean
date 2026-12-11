import Correction
import Perennial.Proof.errors.Base
import GeneratedProof.github_com.roasbeef.libp521.bip32

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.bip32

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.bip32.Assumptions]

instance : IsPkgInit (IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 :=
  define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 :=
  build_get_is_pkg_init_wf

theorem wp_chainCode_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 }}
      (App (Val (Loc.null @!! go.GoType.PointerType ExtendedKey.ty @!! go!"ChainCode")) (Val #()))
    {{ RET #slice.nil; True }} := by
  wp_start
  wp_auto
  wp_end

omit package_sem in
private theorem owned_chain (p : Loc) (a : GoArray w8 64) :
    (typedPointsto p a (DFrac.own 1) : IProp GF) ⊢
      slice.mk p (W64 64) (W64 64) ↦* a.arr := by
  obtain ⟨xs⟩ := a
  iintro H
  ihave %hlen := array_len _ _ _ _ $$ H
  iapply slice_array p 64 (array.mk 64 xs) (by simp only; omega)
  iexact H

-- Keep the original key at the caller's fraction and give the caller
-- full ownership of the returned array. The separating conjunction
-- rules out a slice into the original key.
theorem wp_chainCode (l : Loc) (k : ExtendedKey) (dq : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 ∗ l ↦{dq} k }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"ChainCode")) (Val #()))
    {{ (s : GoSlice), RET #s; l ↦{dq} k ∗ s ↦* k.chain'.arr ∗
      ⌜s.len = W64 64 ∧ s.cap = W64 64⌝ }} := by
  wp_start
  wp_auto
  ihave %hl := typedPointsto_not_null _ _ _ $$ Hpre
  rw [decide_eq_false hl]
  wp_auto
  iStructNamed Hpre
  wp_auto
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
  iapply HΦ
  isplitr [chain]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  isplitl [chain]
  · rw [show W64 64 - W64 0 = W64 64 from rfl]
    iapply owned_chain chain_ptr k.chain'
    iexact chain
  ipureintro
  exact ⟨rfl,rfl⟩

end
end Perennial
