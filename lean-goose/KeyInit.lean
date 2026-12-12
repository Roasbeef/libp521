import PublicKey
import ChainCode
import SignatureBytes
import Perennial.Proof.io.Link

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

section
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.Assumptions]

omit package_sem in
private theorem curve_import :
    curveReady (GF := GF) ⊢
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve := by
  iintro ready
  iunfold curveReady at ready
  icases ready with ⟨pkg,_⟩
  iexact pkg

-- Keep the initialized table alongside the ordinary import facts.
-- The package map supplies the same assertion on repeated imports.
def keysReady : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗ curveReady)

instance keysReady_persistent : Persistent (keysReady (GF := GF)) := by
  unfold keysReady
  infer_instance

theorem wp_keys_init (get : GoString → IProp GF)
    (h : get pkg_id.github_com.roasbeef.libp521 = keysReady)
    (hc : get pkg_id.github_com.roasbeef.libp521.internal.curve = curveReady)
    (hb : GetIsPkgInitProp pkg_id.encoding.binary get)
    (hm : GetIsPkgInitProp pkg_id.math.bits get)
    (ha : GetIsPkgInitProp pkg_id.sync.atomic get) (sha : SHA3InitSpec get)
    (hi : GetIsPkgInitProp pkg_id.io get)
    (he : GetIsPkgInitProp pkg_id.errors get) :
    {{ ownInitializing get }}
      (App (Val github_com.roasbeef.libp521.initialize') (Val #()))
    {{ RET #(); ownInitializing get ∗ keysReady }} := by
  wp_start as Hown
  iapply wp_package_init (heq := h) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_curve_init get hc hb hm ha sha $$ Hown as ⟨Hown,#ready⟩
  wp_apply io.wp_initialize' _ hi $$ Hown as ⟨Hown,#input⟩
  wp_apply errors.wp_initialize' _ he $$ Hown as ⟨Hown,#err⟩
  ihave #curve := curve_import $$ ready
  iframe Hown
  iunfold keysReady
  iframe ready
  is_pkg_init_finish

end

section
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.bip32.Assumptions]

-- HD imports both the root package and the curve directly. Both
-- initialization calls must use the same entry for the curve.
def bip32Ready : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 ∗ curveReady)

instance bip32Ready_persistent : Persistent (bip32Ready (GF := GF)) := by
  unfold bip32Ready
  infer_instance

theorem wp_bip32_init (get : GoString → IProp GF)
    (h : get pkg_id.github_com.roasbeef.libp521.bip32 = bip32Ready)
    (hk : get pkg_id.github_com.roasbeef.libp521 = keysReady)
    (hc : get pkg_id.github_com.roasbeef.libp521.internal.curve = curveReady)
    (hb : GetIsPkgInitProp pkg_id.encoding.binary get)
    (hm : GetIsPkgInitProp pkg_id.math.bits get)
    (ha : GetIsPkgInitProp pkg_id.sync.atomic get) (sha : SHA3InitSpec get)
    (hi : GetIsPkgInitProp pkg_id.io get)
    (he : GetIsPkgInitProp pkg_id.errors get) :
    {{ ownInitializing get }}
      (App (Val github_com.roasbeef.libp521.bip32.initialize') (Val #()))
    {{ RET #(); ownInitializing get ∗ bip32Ready }} := by
  wp_start as Hown
  iapply wp_package_init (heq := h) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_curve_init get hc hb hm ha sha $$ Hown as ⟨Hown,#ready⟩
  wp_apply wp_keys_init get hk hc hb hm ha sha hi he $$ Hown as ⟨Hown,#keys⟩
  iunfold keysReady at keys
  icases keys with ⟨#root,_⟩
  wp_apply errors.wp_initialize' _ he $$ Hown as ⟨Hown,#err⟩
  wp_apply encoding.binary.wp_initialize' _ hb $$ Hown as ⟨Hown,#binary⟩
  ihave #curve := curve_import $$ ready
  iframe Hown
  iunfold bip32Ready
  iframe ready
  is_pkg_init_finish

end

section
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

-- Schnorr imports io directly as well as through the root package.
def schnorrReady : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗ curveReady)

instance schnorrReady_persistent : Persistent (schnorrReady (GF := GF)) := by
  unfold schnorrReady
  infer_instance

theorem wp_schnorr_init (get : GoString → IProp GF)
    (h : get pkg_id.github_com.roasbeef.libp521.schnorr = schnorrReady)
    (hk : get pkg_id.github_com.roasbeef.libp521 = keysReady)
    (hc : get pkg_id.github_com.roasbeef.libp521.internal.curve = curveReady)
    (hb : GetIsPkgInitProp pkg_id.encoding.binary get)
    (hm : GetIsPkgInitProp pkg_id.math.bits get)
    (ha : GetIsPkgInitProp pkg_id.sync.atomic get) (sha : SHA3InitSpec get)
    (hi : GetIsPkgInitProp pkg_id.io get)
    (he : GetIsPkgInitProp pkg_id.errors get) :
    {{ ownInitializing get }}
      (App (Val github_com.roasbeef.libp521.schnorr.initialize') (Val #()))
    {{ RET #(); ownInitializing get ∗ schnorrReady }} := by
  wp_start as Hown
  iapply wp_package_init (heq := h) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_curve_init get hc hb hm ha sha $$ Hown as ⟨Hown,#ready⟩
  wp_apply wp_keys_init get hk hc hb hm ha sha hi he $$ Hown as ⟨Hown,#keys⟩
  iunfold keysReady at keys
  icases keys with ⟨#root,_⟩
  wp_apply io.wp_initialize' _ hi $$ Hown as ⟨Hown,#input⟩
  wp_apply errors.wp_initialize' _ he $$ Hown as ⟨Hown,#err⟩
  ihave #curve := curve_import $$ ready
  iframe Hown
  iunfold schnorrReady
  iframe ready
  is_pkg_init_finish

end

end
end Perennial
