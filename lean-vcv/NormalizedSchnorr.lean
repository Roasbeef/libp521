module
public import VCVio.Schemes.Schnorr.SigmaProtocol
public import VCVio.CryptoFoundations.FiatShamir.Sigma.Security
public import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-!
# Sign-normalized commitments in the uniform-scalar Schnorr game

The challenge oracle sees an encoded commitment, not the full point.
Two opposite nonces can encode identically. The signer normalizes the
nonce before computing its response; the simulator instead normalizes
both the challenge and response. This costs a factor of two in the
bound for collisions when programming the challenge oracle.

This intermediate game samples the *full* scalar field, including zero,
for keys, nonces and challenges. The codec must therefore also handle
the identity (for example with a reserved symbol). It is not yet the
byte-level signing game with its key normalization and failure cases.
-/

@[expose] public section

open OracleComp OracleSpec DiffieHellman
open scoped ENNReal

namespace P521.NormalizedSchnorr

def orient {A : Type} [Neg A] (flip : Bool) (a : A) := if flip then -a else a

structure Codec (G C : Type) [Neg G] where
  encode : G → C
  lift : C → G
  flip : G → Bool
  correct : ∀ R, lift (encode R) = orient (flip R) R

variable (F : Type) [Field F] [SampleableType F]
  {G C : Type} [AddCommGroup G] [Module F G] [DecidableEq G] [SampleableType G]
  (g : G) (e : Codec G C)

def sigma : SigmaProtocol ProbComp G F C F F F (fun pk sk => decide (sk • g = pk)) where
  commit _ _ := do
    let r ← $ᵗ F
    return (e.encode (r • g), orient (e.flip (r • g)) r)
  respond _ sk k c := pure (k + c * sk)
  verify pk x c z := decide (z • g = e.lift x + c • pk)
  sim _ := e.encode <$> ($ᵗ G)
  extract := (Schnorr.sigma F G g).extract

theorem complete : (sigma F g e).PerfectlyComplete := by
  intro pk sk h ω
  rw [← prEvent_eq_evalDist_singleton]
  have hk : sk • g = pk := of_decide_eq_true h
  have check (r c : F) :
      (orient (e.flip (r • g)) r + c * sk) • g = e.lift (e.encode (r • g)) + c • pk := by
    rw [add_smul, mul_smul, hk, e.correct]
    cases e.flip (r • g) <;> simp [orient]
  simp only [sigma, monad_norm]
  simp [check]

theorem sound : (sigma F g e).SpeciallySound := by
  intro pk x c d z w h hv hw
  exact Schnorr.sigma_speciallySound F G g pk (e.lift x) c d z w h hv hw

def project (t : G × F × F) : C × F × F :=
  (e.encode t.1, orient (e.flip t.1) t.2.1, orient (e.flip t.1) t.2.2)

def simulator (pk : G) : ProbComp (C × F × F) :=
  project F e <$> Schnorr.simTranscript F G g pk

-- For fixed r, c ↦ ±c remains uniform. Negating c alone in the
-- simulator would not preserve the verification equation.
theorem hvzk : (sigma F g e).PerfectHVZK (simulator F g e) := by
  intro pk sk h
  refine EvalDistEq.trans ?_ ((Schnorr.sigma_hvzk F G g pk sk h).map (project F e))
  simp only [ChallengeVerifyProtocol.realTranscript_probComp, sigma, Schnorr.sigma, monad_norm]
  refine EvalDistEq.bind_right ($ᵗ F) ?_
  intro r
  have perm : Function.Bijective (orient (e.flip (r • g)) : F → F) := by
    apply Function.Involutive.bijective
    intro c
    cases e.flip (r • g) <;> simp [orient]
  have changeSign := (SampleableType.map_uniformSample_evalDistEq_of_bijective perm).map
    (fun c => (e.encode (r • g), c, orient (e.flip (r • g)) r + c * sk))
  cases hr : e.flip (r • g) <;>
    simpa only [project, hr, orient, Bool.false_eq_true, ite_false, ite_true, monad_norm,
      Function.comp_def, neg_mul, neg_add, add_comm] using changeSign.symm

theorem predictability [Fintype F] (hg : Function.Bijective (· • g : F → G)) :
    (sigma F g e).simCommitPredictability (simulator F g e)
      (2 * (Fintype.card F : ℝ≥0∞)⁻¹) := by
  intro pk x
  have bound := Schnorr.sigma_simCommitPredictability F G g hg pk
  let p := fun t : G × F × F => t.1 = e.lift x
  let q := fun t : G × F × F => t.1 = -e.lift x
  have cover (t : G × F × F) (h : e.encode t.1 = x) : p t ∨ q t := by
    subst x
    simp only [p, q, e.correct]
    cases e.flip t.1 <;> simp [orient]
  have hit := prEvent_mono (Schnorr.simTranscript F G g pk) _ _ cover
  have prob := (hit.trans (prEvent_or_le _ p q)).trans
    (add_le_add (bound (e.lift x)) (bound (-e.lift x)))
  simpa only [simulator, prEvent_norm, project, two_mul] using prob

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
      ((qS : ℝ≥0∞) * (qS + qH) * (2 * (Fintype.card F : ℝ≥0∞)⁻¹))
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

end P521.NormalizedSchnorr
