import PackedPoint
import SignTrace
import ParseScalar
import Initialize

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- Signing retains the original scalar. Both uses of signingKey return
-- the full point with the affine parity encoded in the high bit.
theorem wp_signingKey (ds : List w64) (size : ds.length = 9)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable field.ty field] :
    {{ curveReady (GF := GF) }}
      (App (Val (@! signingKey)) (Val #(array.mk 9 ds)))
    {{ (x : GoArray w8 66), RET #x;
      ⌜Triple.packedEncoding (Limbs.valOf ds) (transcriptBytes x.arr)⌝ }} := by
  wp_start as #ready
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_mulBase_ready ds size $$ ready as %q %hq
  wp_apply wp_packed q _ hq convert66 as %out %ok %enc
  iapply HΦ
  ipureintro
  change Packed (Triple.accumulate (Limbs.valOf ds) 105) out ok at enc
  unfold Packed at enc
  unfold Triple.packedEncoding
  split at enc
  · rename_i inf
    dsimp only
    rw [inf,enc.2]
    have zero : (0 : Nat)^(p-2) = 0 := Nat.zero_pow (by decide)
    simp only [zero,Nat.mul_zero,Nat.zero_mod,pack,Nat.zero_add]
    rw [Nat.zero_mul]
    have bytes : be 66 0 = Array.replicate 66 (0 : UInt8) := by
      apply Array.ext <;> simp [be]
    rw [bytes]
    rfl
  · exact enc.2

end
end Perennial
