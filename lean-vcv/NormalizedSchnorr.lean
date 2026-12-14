module
public import VCVio.Schemes.Schnorr.SigmaProtocol
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Security
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-!
# Injective commitments in the uniform-scalar Schnorr game

The codec preserves each full point. A fixed encoded commitment has
at most one preimage, so programming the challenge incurs the same
collision bound as ordinary Schnorr. The intermediate game samples
the full scalar field. The codec includes a symbol for the identity.
-/

@[expose] public section

open OracleComp OracleSpec DiffieHellman
open scoped ENNReal

namespace P521.PackedSchnorr

structure Codec (G C : Type) where
  encode : G → C
  lift : C → G
  correct : ∀ R, lift (encode R) = R

variable (F : Type) [Field F] [SampleableType F]
  {G C : Type} [AddCommGroup G] [Module F G] [DecidableEq G] [SampleableType G]
  (g : G) (e : Codec G C)

def sigma : SigmaProtocol ProbComp G F C F F F (fun pk sk => decide (sk • g = pk)) where
  commit _ _ := do
    let r ← $ᵗ F
    return (e.encode (r • g), r)
  respond _ sk k c := pure (k + c * sk)
  verify pk x c z := decide (z • g = e.lift x + c • pk)
  sim _ := e.encode <$> ($ᵗ G)
  extract := (Schnorr.sigma F G g).extract

theorem complete : (sigma F g e).PerfectlyComplete := by
  intro pk sk h ω
  rw [← prEvent_eq_evalDist_singleton]
  have hk : sk • g = pk := of_decide_eq_true h
  have check (r c : F) :
      (r + c * sk) • g = e.lift (e.encode (r • g)) + c • pk := by
    rw [add_smul, mul_smul, hk, e.correct]
  simp only [sigma, monad_norm]
  simp [check]

theorem sound : (sigma F g e).SpeciallySound := by
  intro pk x c d z w h hv hw
  exact Schnorr.sigma_speciallySound F G g pk (e.lift x) c d z w h hv hw

def project (t : G × F × F) : C × F × F :=
  (e.encode t.1, t.2)

def simulator (pk : G) : ProbComp (C × F × F) :=
  project F e <$> Schnorr.simTranscript F G g pk

theorem hvzk : (sigma F g e).PerfectHVZK (simulator F g e) := by
  intro pk sk h
  refine EvalDistEq.trans ?_ ((Schnorr.sigma_hvzk F G g pk sk h).map (project F e))
  simp only [ChallengeVerifyProtocol.realTranscript_probComp, sigma, Schnorr.sigma, monad_norm]
  rfl

theorem predictability [Fintype F] (hg : Function.Bijective (· • g : F → G)) :
    (sigma F g e).simCommitPredictability (simulator F g e)
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  intro pk x
  have bound := Schnorr.sigma_simCommitPredictability F G g hg pk
  have cover (t : G × F × F) (h : e.encode t.1 = x) : t.1 = e.lift x := by
    rw [← h, e.correct]
  have hit := prEvent_mono (Schnorr.simTranscript F G g pk) _ _ cover
  simpa only [simulator, prEvent_norm, project] using hit.trans (bound (e.lift x))

variable [Fintype F] [DecidableEq F] [DecidableEq C]
  (M : Type) [DecidableEq M]

/-- A bounded-query EUF-CMA forgery implies a solver for the discrete-log
relation. The reduction is VCVio's signing simulator and replay fork. -/
theorem euf_cma (hg : Function.Bijective (· • g : F → G))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM (sigma F g e) (dlogGenerable F g) M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := C) (Chal := F)
      (S' := C × F) (oa := adv.main pk) qS qH) :
    letI : Inhabited F := ⟨0⟩
    let eps := SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := C) (Chal := F) M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (Fintype.card F : ℝ≥0∞)⁻¹)
    eps * (eps / (qH + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv F) ≤
      Pr{let x ← (hardRelationExperiment (dlogGenerable F g)
        (FiatShamir.cmaReduction (sigma F g e) (dlogGenerable F g) M
          (simulator F g e) adv qH))}[x = true] := by
  let : Inhabited F := ⟨0⟩
  have h := FiatShamir.euf_cma_bound (sigma F g e) (dlogGenerable F g) M
    (sound F g e) (simulator F g e) 0
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp (hvzk F g e))
    _ (predictability F g e hg) adv qS qH hQ
  simpa only [mul_zero, zero_add] using h

end P521.PackedSchnorr
