import MuSigWeightFork
import VCVio.OracleComp.EvalDist.DiscreteTVDistPi

/-!
Sample one independent 66-byte string at each position of a fixed roster.
The distance bound charges all positions, even the second position whose
coefficient the aggregate replaces with one.
-/

namespace P521.Spec.Security.MuSig.WeightFork

open SchnorrCurve OracleComp
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance (k : Nat) : SampleableType (Weights k) := SampleableType.ofFintype _
local instance (k : Nat) : SampleableType (Fin k → ChallengeDraw) := SampleableType.ofFintype _
local instance (k : Nat) : MeasurableSpace (Weights k) := ⊤

def reducedDraw (k : Nat) : ProbComp (Weights k) :=
  (fun u i => reducedChallenge (u i)) <$> ($ᵗ (Fin k → ChallengeDraw))

theorem reduced_tv (k : Nat) :
    measureETVDist (reducedDraw k) (draw k) ≤ ↑k * drawEpsilon := by
  let gap := discreteTVDist (reducedChallenge <$> ($ᵗ ChallengeDraw)) ($ᵗ Scalar)
  have single : ENNReal.ofReal gap = drawEpsilon := by
    unfold gap
    rw [ofReal_discreteTVDist_eq]
    exact challenge_tv
  have table := discreteTVDist_map_uniform_pi_le_sum
    (fun _ : Fin k => Scalar) (fun _ => ChallengeDraw) (fun _ => reducedChallenge)
    (fun _ => gap) (fun _ => le_rfl)
  have h := ENNReal.ofReal_le_ofReal table
  rw [ofReal_discreteTVDist_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, single] at h
  exact h

/-- Once the vector is sampled the test may use it arbitrarily. -/
theorem reduced_bound {k : Nat} {α : Type} (test : Weights k → ProbComp α) (event : α → Prop) :
    Pr{let z ← reducedDraw k >>= test}[event z] ≤
      Pr{let z ← draw k >>= test}[event z] + ↑k * drawEpsilon := by
  let : MeasurableSpace α := ⊤
  refine (prEvent_le_prEvent_add_measureETVDist _ _ event Measurable.of_discrete).trans
    (add_le_add le_rfl ?_)
  exact (measureETVDist_bind_le _ _ test Measurable.of_discrete).trans (reduced_tv k)

end
end P521.Spec.Security.MuSig.WeightFork
