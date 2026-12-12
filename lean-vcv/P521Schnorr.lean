import SchnorrCurve
import NormalizedSchnorr

/-! Instantiate the normalized-commitment reduction with the verified
    P-521 group, scalar field, and actual x-only encoding. The game still
    uses independent full-field challenges and nonces; all zero scalar
    cases represent the identity in the group rather than a wire value. -/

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

def codec : P521.NormalizedSchnorr.Codec Point (Option XOnly) where
  encode := encode
  lift := lift
  flip := flip
  correct := lift_encode

abbrev rSigma := P521.NormalizedSchnorr.sigma Scalar generator codec

-- Normalize the public key *and* its witness before the message-signing
-- game. This is distinct from the nonce normalization in the Σ protocol.
def keyGen : GenerableRelation Point Scalar (fun pk sk => decide (sk • generator = pk)) where
  gen := do
    let d ← $ᵗ Scalar
    let p := d • generator
    return (normal p, orient (flip p) d)
  gen_sound p a h := by
    obtain ⟨d,_,e⟩ := mem_support_bind_peel _ _ h
    have pair := eq_of_mem_support_pure _ e
    injection pair with hp ha
    rw [hp,ha]
    exact decide_eq_true (normal_raw_eq _ _ rfl)

-- Translate a witness for the normalized target back to one for the
-- original target. The choice of sign requires only the public point.
def unnormalize (solver : Point → ProbComp Scalar) : DLogAdversary Scalar Point :=
  fun _ p => (orient (flip p)) <$> solver (normal p)

theorem normalized_dlog (solver : Point → ProbComp Scalar) :
    hardRelationExperiment keyGen solver = dlogExperiment generator (unnormalize solver) := by
  unfold hardRelationExperiment keyGen dlogExperiment unnormalize
  simp only [monad_norm, Function.comp_def]
  apply bind_congr
  intro d
  apply bind_congr
  intro a
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  rw [← normal_raw_eq (d • generator) d rfl]
  have inj (x y : Scalar) : x • generator = y • generator ↔ x = y :=
    generator_bijective.1.eq_iff
  rw [inj]
  cases flip (d • generator) <;> simp [orient, neg_eq_iff_eq_neg]

theorem wire_valid (sp : Profile) (pk nonce : XOnly) (m : Bytes) (z : Scalar) :
    verify sp pk.val m (nonce.val ++ be 66 z.val) =
      rSigma.verify (point pk) (some nonce) (challenge sp pk.val m nonce.val) z := by
  change verify sp pk.val m (nonce.val ++ be 66 z.val) =
    decide (z • generator = point nonce + challenge sp pk.val m nonce.val • point pk)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact verify_valid _ _ _ _ _

/-- Pointcheval–Stern query bound instantiated at the actual curve and
    normalized public keys. Message/nonce hash queries are typed and
    scalar-valued: this is not yet the shared byte-oracle experiment. -/
theorem p521_euf_cma (adv : SignatureAlg.UnforgeableAdversary (FiatShamir.inROM
      rSigma keyGen Bytes)) (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := Bytes) (Commit := Option XOnly)
      (Chal := Scalar) (S' := Option XOnly × Scalar) (oa := adv.main pk) qS qH) :
    let eps := SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := Option XOnly) (Chal := Scalar) Bytes) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (2 * (n : ℝ≥0∞)⁻¹))
    eps * (eps / (qH + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv Scalar) ≤
      Pr{let x ← (dlogExperiment generator (unnormalize (FiatShamir.cmaReduction rSigma keyGen Bytes
        (P521.NormalizedSchnorr.simulator Scalar generator codec) adv qH)))}[x = true] := by
  rw [← normalized_dlog]
  have h := FiatShamir.euf_cma_bound rSigma keyGen Bytes
    (P521.NormalizedSchnorr.sound Scalar generator codec)
    (P521.NormalizedSchnorr.simulator Scalar generator codec)
    0 ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp
      (P521.NormalizedSchnorr.hvzk Scalar generator codec))
    _ (P521.NormalizedSchnorr.predictability Scalar generator codec generator_bijective)
    adv qS qH hQ
  simpa only [mul_zero, zero_add, ZMod.card] using h

end

end P521.Spec.SchnorrCurve
