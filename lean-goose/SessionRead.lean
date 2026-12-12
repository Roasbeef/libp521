import SignatureBytes
import Perennial.Proof.bytes.Base
import Perennial.Proof.slices.Base
import GeneratedProof.github_com.roasbeef.libp521.schnorr.musig2

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2

-- The count starts at one because the local slot is already occupied.
-- Up to the local index we subtract that slot. Above it we keep the count.
def peerSlot (index count : w64) :=
  if sint.Z count ≤ sint.Z index then count - W64 1 else count

theorem peer_bounds (index count total : w64)
    (valid : 1 ≤ sint.Z count) (room : sint.Z count < sint.Z total) :
    0 ≤ sint.Z (peerSlot index count) ∧ sint.Z (peerSlot index count) < sint.Z total ∧
    peerSlot index count ≠ index := by
  unfold peerSlot
  split <;> word

theorem peer_distinct (index i j : w64)
    (first : 1 ≤ sint.Z i) (later : sint.Z i < sint.Z j) :
    sint.Z (peerSlot index i) < sint.Z (peerSlot index j) := by
  unfold peerSlot
  split <;> split <;> word

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

instance : IsPkgInit (IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 :=
  define_is_pkg_init iprop(True)
instance : GetIsPkgInitWf (IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 :=
  build_get_is_pkg_init_wf

theorem wp_num_signers (l : Loc) (c : Context) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗ l ↦ c }}
      (App (Val (l @!! go.GoType.PointerType Context.ty @!! go!"NumRegisteredSigners")) (Val #()))
    {{ RET #c.keys'.len; l ↦ c }} := by
  wp_start as ctx
  ihave %hl := typedPointsto_not_null _ _ _ $$ ctx
  iStructNamed ctx
  wp_auto
  iapply HΦ
  iapply typedPointsto_combine _ _ _ hl
  simp only [TypedPointsto.typedPointstoDef]
  iframe

-- Each session points to the shared round. Both resources are returned.
theorem wp_num_nonces (l r : Loc) (state : round) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      l ↦ Session.mk r ∗ r ↦ state }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"NumRegisteredNonces")) (Val #()))
    {{ RET #state.numNonces'; l ↦ Session.mk r ∗ r ↦ state }} := by
  wp_start as ⟨session,state⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ session
  ihave %hr := typedPointsto_not_null _ _ _ $$ state
  iStructNamed session
  iStructNamed state
  wp_auto
  iapply HΦ
  isplitl [round]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply typedPointsto_combine _ _ _ hr
  simp only [TypedPointsto.typedPointstoDef]
  iframe

theorem wp_final_sig (l r : Loc) (state : round) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      l ↦ Session.mk r ∗ r ↦ state }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"FinalSig")) (Val #()))
    {{ RET #state.final'; l ↦ Session.mk r ∗ r ↦ state }} := by
  wp_start as ⟨session,state⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ session
  ihave %hr := typedPointsto_not_null _ _ _ $$ state
  iStructNamed session
  iStructNamed state
  wp_auto
  iapply HΦ
  isplitl [round]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply typedPointsto_combine _ _ _ hr
  simp only [TypedPointsto.typedPointstoDef]
  iframe

theorem wp_peer (l r : Loc) (state : round) (count : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      l ↦ Session.mk r ∗ r ↦ state }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"peer")) (Val #count))
    {{ RET #(peerSlot state.index' count); l ↦ Session.mk r ∗ r ↦ state }} := by
  wp_start as ⟨session,state⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ session
  ihave %hr := typedPointsto_not_null _ _ _ $$ state
  iStructNamed session
  iStructNamed state
  wp_auto
  wp_if_destruct
  all_goals
    simp only [peerSlot,Hif,ite_true,ite_false]
    iapply HΦ
    isplitl [round]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply typedPointsto_combine _ _ _ hr
    simp only [TypedPointsto.typedPointstoDef]
    iframe

end
end Perennial
