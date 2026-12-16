import SessionRead

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

-- The option copies the slice header. NewContext is responsible for
-- reading the keys and making its own copy of their encodings.
theorem wp_known_signers (keys : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 }}
      (App (Val (@! WithKnownSigners)) (Val #keys))
    {{ (f : GoFunc), RET #f; □ ∀ (l : Loc) (o : contextOptions) (Φ : val → IProp GF),
      l ↦ o -∗ ▷ (l ↦ contextOptions.mk keys o.tweaks' -∗ Φ #()) -∗
        WP (App (Val #f) (Val #l)) {{ Φ }} }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist keys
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

-- Choosing a reader preserves any previously supplied message.
theorem wp_nonce_reader (r : io.Reader) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 }}
      (App (Val (@! WithNonceReader)) (Val #r))
    {{ (f : GoFunc), RET #f; □ ∀ (l : Loc) (o : sessionOptions) (Φ : val → IProp GF),
      l ↦ o -∗ ▷ (l ↦ sessionOptions.mk o.msg' r o.pair' -∗ Φ #()) -∗
        WP (App (Val #f) (Val #l)) {{ Φ }} }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist r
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

-- The captured message lives at a stable address across applications.
theorem wp_with_message (msg : GoArray w8 32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 }}
      (App (Val (@! WithMessage)) (Val #msg))
    {{ (f : GoFunc), RET #f; ∃ (ptr : Loc), ptr ↦{DFrac.discard} msg ∗ □ ∀ (l : Loc) (o : sessionOptions) (Φ : val → IProp GF),
      l ↦ o -∗ ▷ (l ↦ sessionOptions.mk ptr o.r' o.pair' -∗ Φ #()) -∗
        WP (App (Val #f) (Val #l)) {{ Φ }} }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist msg
  imodintro
  iapply HΦ
  iexists msg_ptr
  isplitr
  · iexact msg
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
