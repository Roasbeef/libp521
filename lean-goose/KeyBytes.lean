import Correction
import Perennial.Proof.io.Base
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

-- Slicing a fixed-width array transfers ownership of its entire contents.
omit package_sem in
theorem owned_bytes (p : Loc) (n : Int) (a : GoArray w8 n) (hn : n < 2^63) :
    (typedPointsto p a (DFrac.own 1) : IProp GF) ⊢
      slice.mk p (W64 n) (W64 n) ↦* a.arr := by
  obtain ⟨xs⟩ := a
  iintro H
  ihave %hlen := array_len _ _ _ _ $$ H
  iapply slice_array p n (array.mk n xs) (by simp only; omega)
  iexact H

-- Value receivers give each call its own array, even for a zero key.
theorem wp_private_bytes (k : PrivateKey) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (k @!! PrivateKey.ty @!! go!"Serialize")) (Val #()))
    {{ (s : GoSlice), RET #s; s ↦* k.key'.arr ∗
      ⌜s.len = W64 66 ∧ s.cap = W64 66⌝ }} := by
  wp_start
  wp_auto
  iStructNamed k
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
    show W64 66 - W64 0 = W64 66 from rfl]
  iapply HΦ
  isplitl [key]
  · iapply owned_bytes _ 66 k.key' (by decide)
    iexact key
  ipureintro
  exact ⟨rfl,rfl⟩

theorem wp_public_bytes (k : PublicKey) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (k @!! PublicKey.ty @!! go!"SerializeCompressed")) (Val #()))
    {{ (s : GoSlice), RET #s; s ↦* k.key'.arr ∗
      ⌜s.len = W64 67 ∧ s.cap = W64 67⌝ }} := by
  wp_start
  wp_auto
  iStructNamed k
  rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
    show W64 67 - W64 0 = W64 67 from rfl]
  iapply HΦ
  isplitl [key]
  · iapply owned_bytes _ 67 k.key' (by decide)
    iexact key
  ipureintro
  exact ⟨rfl,rfl⟩

end
end Perennial
