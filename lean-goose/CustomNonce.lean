import SignatureBytes

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]


-- Applying the option copies the captured bytes to the destination.
-- The closure can be reused because the captured array is immutable.
theorem wp_customNonce (aux : GoArray w8 32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (@! CustomNonce)) (Val #aux))
    {{ (f : GoFunc), RET #f; □ ∀ (l : Loc) (o : signOptions) (Φ : val → IProp GF),
      l ↦ o -∗ ▷ (l ↦ signOptions.mk aux -∗ Φ #()) -∗
        WP (App (Val #f) (Val #l)) {{ Φ }} }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist aux
  imodintro
  iapply HΦ
  imodintro
  iintro %l %o %post dst cont
  ihave %hl := typedPointsto_not_null _ _ _ $$ dst
  iStructNamed dst
  wp_auto
  iapply cont
  iapply typedPointsto_combine _ _ _ hl
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end
end Perennial
