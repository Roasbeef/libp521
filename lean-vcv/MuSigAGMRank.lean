import MuSigAGMResidual
import MuSigAGMProbability

/-!
A local bound for the rank test. The peer may choose a representation
of the final nonce after the weights, but before the fresh challenge.
The signing rows in the last theorem are fixed before the weights.
This order is stronger than the one available in an arbitrary history.
-/
namespace P521.Spec.Security.MuSig.AGM

open OracleComp SchnorrCurve OMDL WeightFork
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

variable {q k : Nat}

theorem signature_residual (nonce : Form q) (keys : Fin k → Form q)
    (w : Weights k) (t e : Scalar) (a : Fin q → Coeff) (i : Option (Fin q)) :
    residual (nonce.signature keys w t e) a i =
      residual nonce a i + e * residual (Form.weighted keys w) a i := by
  cases i with
  | none =>
    simp only [residual,Form.signature,add_mul,Finset.sum_add_distrib]
    rw [mul_sub,Finset.mul_sum]
    simp only [mul_assoc]
    ring
  | some i => simp only [residual,Form.signature]; ring

theorem weighted_key (keys : Fin k → Form q) (w : Weights k) (a : Fin q → Coeff) :
    residual (Form.weighted keys w) a none =
      AffineFork.coeff (fun j => residual (keys j) a none) w := by
  simp only [residual,Form.weighted,AffineFork.coeff,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- No weight distribution is needed when a residual slope survives.
    It can belong to the key or either party's use of a published pair. -/
theorem fresh_bound (nonce : Form q) (keys : Fin k → Form q) (w : Weights k)
    (t : Scalar) (a : Fin q → Coeff)
    (nz : ∃ i, residual (Form.weighted keys w) a i ≠ 0) :
    Pr{let e ← reducedChallenge <$> ($ᵗ ChallengeDraw)}[
      ∀ i, residual (nonce.signature keys w t e) a i = 0] ≤ 129 / (256^66 : Nat) := by
  simp only [signature_residual]
  exact affine_reduced_bound _ _ nz

/-- The honest key has coefficient one even after eliminating every
    first nonce scalar. Other keys may depend on both points in each pair. -/
theorem fixed_rows_bound (nonce : Weights k → Form q) (keys : Fin k → Form q)
    (j : Fin k) (honest : keys j = Form.honest) (t : Weights k → Scalar)
    (a : Fin q → Coeff) :
    Pr{let w ← reducedDraw k; let e ← reducedChallenge <$> ($ᵗ ChallengeDraw)}[
      ∀ i, residual ((nonce w).signature keys w (t w) e) a i = 0] ≤
      (n : ℝ≥0∞)⁻¹ + 129 / (256^66 : Nat) + ↑k * drawEpsilon := by
  simp only [signature_residual]
  refine weighted_reduced_bound (fun w => residual (nonce w) a)
    (fun w => residual (Form.weighted keys w) a)
    (fun l => residual (keys l) a none) j ?_ (fun w => weighted_key keys w a)
  simp [honest,residual,Form.honest]

end
end P521.Spec.Security.MuSig.AGM
