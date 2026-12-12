import KeyInit
import Perennial.Proof.bytes.initialize
import Perennial.Proof.slices.Link
import SessionRead

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

-- The session package uses the same immutable table as Schnorr.
def musigReady : IProp GF :=
  iprop(isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗ curveReady)

instance musigReady_persistent : Persistent (musigReady (GF := GF)) := by
  unfold musigReady
  infer_instance

theorem wp_musig_init (get : GoString → IProp GF)
    (h : get pkg_id.github_com.roasbeef.libp521.schnorr.musig2 = musigReady)
    (hs : get pkg_id.github_com.roasbeef.libp521.schnorr = schnorrReady)
    (hbs : GetIsPkgInitProp pkg_id.bytes get)
    (hsl : GetIsPkgInitProp pkg_id.slices get)
    (hk : get pkg_id.github_com.roasbeef.libp521 = keysReady)
    (hc : get pkg_id.github_com.roasbeef.libp521.internal.curve = curveReady)
    (hb : GetIsPkgInitProp pkg_id.encoding.binary get)
    (hm : GetIsPkgInitProp pkg_id.math.bits get)
    (ha : GetIsPkgInitProp pkg_id.sync.atomic get) (sha : SHA3InitSpec get)
    (hi : GetIsPkgInitProp pkg_id.io get)
    (he : GetIsPkgInitProp pkg_id.errors get) :
    {{ ownInitializing get }}
      (App (Val github_com.roasbeef.libp521.schnorr.musig2.initialize') (Val #()))
    {{ RET #(); ownInitializing get ∗ musigReady }} := by
  wp_start as Hown
  iapply wp_package_init (heq := h) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply io.wp_initialize' _ hi $$ Hown as ⟨Hown,#input⟩
  wp_apply wp_schnorr_init get hs hk hc hb hm ha sha hi he $$ Hown as ⟨Hown,#schnorr⟩
  iunfold schnorrReady at schnorr
  icases schnorr with ⟨#sig,_⟩
  wp_apply wp_curve_init get hc hb hm ha sha $$ Hown as ⟨Hown,#ready⟩
  wp_apply wp_keys_init get hk hc hb hm ha sha hi he $$ Hown as ⟨Hown,#keys⟩
  iunfold keysReady at keys
  icases keys with ⟨#root,_⟩
  wp_apply slices.wp_initialize' _ hsl $$ Hown as ⟨Hown,#slicePkg⟩
  wp_apply errors.wp_initialize' _ he $$ Hown as ⟨Hown,#err⟩
  wp_apply bytes.initialize'.wp_proof errors.wp_initialize' io.wp_initialize' errors.wp_New
    get hbs $$ Hown as ⟨Hown,#bytesPkg⟩
  ihave #curve : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  iframe Hown
  iunfold musigReady
  iframe ready
  is_pkg_init_finish

end
end Perennial
