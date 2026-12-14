import SchnorrCurve
import NormalizedSchnorr

/-! Instantiate the injective-commitment reduction with P-521 and
    packed points. The intermediate game samples independent full-field
    challenges and nonces, using a separate symbol for the identity. -/

namespace P521.Spec.SchnorrCurve

open OracleComp OracleSpec DiffieHellman
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

local instance : Fintype Point := Fintype.ofFinite _
local instance : DecidableEq Point := Classical.decEq _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : SampleableType Point := SampleableType.ofFintype _

def codec : P521.PackedSchnorr.Codec Point (Option PackedPoint) where
  encode := encode
  lift := lift
  correct := lift_encode

abbrev rSigma := P521.PackedSchnorr.sigma Scalar generator codec

abbrev keyGen := dlogGenerable Scalar generator

def asDLog (solver : Point → ProbComp Scalar) : DLogAdversary Scalar Point :=
  fun _ p => solver p

theorem packed_dlog (solver : Point → ProbComp Scalar) :
    hardRelationExperiment keyGen solver = dlogExperiment generator (asDLog solver) := by
  unfold hardRelationExperiment keyGen dlogGenerable dlogExperiment asDLog
  simp only [monad_norm]
  apply bind_congr
  intro d
  apply bind_congr
  intro a
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact generator_bijective.1.eq_iff

theorem wire_valid (sp : Profile) (pk nonce : PackedPoint) (m : Bytes) (z : Scalar) :
    verify sp pk.val m (nonce.val ++ be 66 z.val) =
      rSigma.verify (point pk) (some nonce) (challenge sp pk.val m nonce.val) z := by
  change verify sp pk.val m (nonce.val ++ be 66 z.val) =
    decide (z • generator = point nonce + challenge sp pk.val m nonce.val • point pk)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact verify_valid _ _ _ _ _

/-- Pointcheval–Stern query bound instantiated at the actual curve and
    packed public keys. Message/nonce hash queries are typed and
    scalar-valued: this is not yet the shared byte-oracle experiment. -/
theorem p521_euf_cma (adv : SignatureAlg.UnforgeableAdversary (FiatShamir.inROM
      rSigma keyGen Bytes)) (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := Bytes) (Commit := Option PackedPoint)
      (Chal := Scalar) (S' := Option PackedPoint × Scalar) (oa := adv.main pk) qS qH) :
    let eps := SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := Option PackedPoint) (Chal := Scalar) Bytes) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (n : ℝ≥0∞)⁻¹)
    eps * (eps / (qH + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv Scalar) ≤
      Pr{let x ← (dlogExperiment generator (asDLog (FiatShamir.cmaReduction rSigma keyGen Bytes
        (P521.PackedSchnorr.simulator Scalar generator codec) adv qH)))}[x = true] := by
  rw [← packed_dlog]
  simpa only [ZMod.card] using P521.PackedSchnorr.euf_cma Scalar generator codec
    Bytes generator_bijective adv qS qH hQ

end

end P521.Spec.SchnorrCurve
