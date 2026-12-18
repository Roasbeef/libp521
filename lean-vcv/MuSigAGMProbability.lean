import MuSigAffine
import MuSigWeightDraw
import MuSigFork
import ChallengePrefix

/-!
After elimination, one residual with nonzero slope determines the only
possible challenge. The residual coefficients are fixed before that fresh
draw. They may depend on the roster weights, but the representation of
the honest point in the distinguished slope must precede the weights.
-/
namespace P521.Spec.Security.MuSig.AGM

open OracleComp SchnorrCurve WeightFork SampleableType
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

local instance : SampleableType Scalar := SampleableType.ofFintype _

variable {k q : Nat}

private theorem affine_bound (a b : Option (Fin q) → Scalar) (nz : ∃ i, b i ≠ 0)
    (challenge : ProbComp Scalar) {ε : ℝ≥0∞}
    (hit : ∀ x, Pr{let e ← challenge}[e = x] ≤ ε) :
    Pr{let e ← challenge}[∀ i, a i + e * b i = 0] ≤ ε := by
  obtain ⟨i,hi⟩ := nz
  refine (prEvent_mono _ _ _ ?_).trans (hit (-a i / b i))
  intro e root
  exact (eq_div_iff hi).mpr (eq_neg_of_add_eq_zero_right (root i))

theorem affine_uniform_bound (a b : Option (Fin q) → Scalar) (nz : ∃ i, b i ≠ 0) :
    Pr{let e ← $ᵗ Scalar}[∀ i, a i + e * b i = 0] ≤ (n : ℝ≥0∞)⁻¹ := by
  refine affine_bound a b nz _ fun x => ?_
  rw [prEvent_uniformSample_eq_singleton,ZMod.card]

/-- Keep the full cell for later probes. Only its first 32 bytes enter
    the verification equation. -/
def shortScalar (u : ChallengeDraw) : Scalar :=
  Short256.embed (SchnorrRoute.first32 u)

abbrev shortRate : ℝ≥0∞ := ((2 : ℝ≥0∞)^256)⁻¹

open SchnorrRoute in
theorem short_hit (x : Scalar) :
    Pr{let u ← $ᵗ ChallengeDraw}[shortScalar u = x] ≤ shortRate := by
  rw [← uniform32_exact.prEvent_eq,uniform32]
  refine le_trans ?_ (AggregateFork.weighted_hit 1 x one_ne_zero)
  apply prEvent_bind_le_prEvent_of_support
  intro e _ miss
  simp only [mul_one] at miss
  simp [complete32,shortScalar,first32,miss]

theorem affine_reduced_bound (a b : Option (Fin q) → Scalar) (nz : ∃ i, b i ≠ 0) :
    Pr{let e ← shortScalar <$> ($ᵗ ChallengeDraw)}[∀ i, a i + e * b i = 0] ≤
      shortRate := by
  refine affine_bound a b nz _ fun x => ?_
  rw [prEvent_map]
  exact short_hit x

variable (a b : Weights k → Option (Fin q) → Scalar) (β : Weights k) (j : Fin k)
    (honest : β j = 1) (pivot : ∀ w, b w none = AffineFork.coeff β w)

include honest pivot

/-- Charge the event that the distinguished slope vanishes, then the
    event that the fresh challenge is its unique root. -/
private theorem weighted_bound (challenge : ProbComp Scalar) {ε : ℝ≥0∞}
    (bound : ∀ w, (∃ i, b w i ≠ 0) →
      Pr{let e ← challenge}[∀ i, a w i + e * b w i = 0] ≤ ε) :
    Pr{let w ← draw k; let e ← challenge}[∀ i, a w i + e * b w i = 0] ≤
      (n : ℝ≥0∞)⁻¹ + ε := by
  have split := prEvent_bind_le_prEvent_add_of_support (draw k)
    (fun w => (fun e => (w,e)) <$> challenge) (fun w => AffineFork.coeff β w = 0)
    (fun z => ∀ i, a z.1 i + z.2 * b z.1 i = 0) (ε := ε) (by
      intro w _ nz
      rw [prEvent_map]
      exact bound w ⟨none,by rw [pivot]; exact nz⟩)
  simpa only [monad_norm,Function.comp_def] using
    split.trans (add_le_add (AffineFork.zero_bound β j honest) le_rfl)

theorem weighted_uniform_bound :
    Pr{let w ← draw k; let e ← $ᵗ Scalar}[∀ i, a w i + e * b w i = 0] ≤
      (n : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞)⁻¹ :=
  weighted_bound a b β j honest pivot _ fun w => affine_uniform_bound (a w) (b w)

theorem weighted_reduced_bound :
    Pr{let w ← reducedDraw k; let e ← shortScalar <$> ($ᵗ ChallengeDraw)}[
      ∀ i, a w i + e * b w i = 0] ≤
      (n : ℝ≥0∞)⁻¹ + shortRate + ↑k * drawEpsilon := by
  have gap := WeightFork.reduced_bound (k := k)
    (fun w => (fun e => (w,e)) <$> (shortScalar <$> ($ᵗ ChallengeDraw)))
    (fun z => ∀ i, a z.1 i + z.2 * b z.1 i = 0)
  simp only [monad_norm,Function.comp_def] at gap ⊢
  refine gap.trans (add_le_add ?_ le_rfl)
  exact weighted_bound a b β j honest pivot _ fun w => affine_reduced_bound (a w) (b w)

end
end P521.Spec.Security.MuSig.AGM
