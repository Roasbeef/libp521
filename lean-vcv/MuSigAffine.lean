import MuSigWeightFork

/-!
Here the other keys come with representations in the generator and the
honest public point. The coefficients of those representations are fixed
before the roster weights are drawn. Under that extra hypothesis one
aggregate logarithm suffices, except when the coefficient of the honest
point vanishes.
-/
namespace P521.Spec.Security.MuSig.AffineFork

open OracleComp SchnorrCurve WeightFork SampleableType
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance (k : Nat) : SampleableType (Weights k) := SampleableType.ofFintype _

variable {k : Nat}

def Represents (points : Fin k → Point) (j : Fin k) (α β : Weights k) : Prop :=
  α j = 0 ∧ β j = 1 ∧ ∀ i, points i = α i • generator + β i • points j

def coeff (β w : Weights k) : Scalar :=
  ∑ i : Fin k, (if i.val = 1 then 1 else w i) * β i

def extract (α β w : Weights k) (z : Scalar × Scalar) : Scalar :=
  (coeff β w)⁻¹ * (z.1 - z.2 - coeff α w)

theorem recover {points : Fin k → Point} {j : Fin k} {α β w : Weights k} {z : Scalar × Scalar}
    (rep : Represents points j α β) (win : wins points w z) (nz : coeff β w ≠ 0) :
    extract α β w z • generator = points j := by
  have split : WeightFork.sum points w = coeff α w • generator + coeff β w • points j := by
    rw [WeightFork.sum, coeff, coeff, Finset.sum_smul, Finset.sum_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rep.2.2 i, smul_add, mul_smul, mul_smul]
  unfold wins at win
  rw [extract, mul_smul, sub_smul, win, split, add_sub_cancel_left, inv_smul_smul₀ nz]

/-- Swapping an independent draw into one position preserves uniformity. -/
private def exchange (i : Fin k) (p : Weights k × Scalar) : Weights k × Scalar :=
  (Function.update p.1 i p.2,p.1 i)

private theorem permutes (i : Fin k) : Function.Bijective (exchange i) := by
  apply Function.Involutive.bijective
  rintro ⟨w,a⟩
  simp [exchange]

private theorem varies (β w : Weights k) (i : Fin k) (random : i.val ≠ 1) (nz : β i ≠ 0) :
    Function.Injective (fun a => coeff β (Function.update w i a)) := by
  intro a b eq
  have h := sub_eq_zero.mpr eq
  dsimp only [coeff] at h
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] at h
  · simp only [random, ite_false, Function.update_self, sub_eq_zero] at h
    exact mul_right_cancel₀ nz h
  · intro t _ ne
    simp [Function.update_of_ne ne]
  · simp

/-- If all non-fixed positions have zero slope, only the second
    position contributes. Its slope and weight are both one. -/
theorem zero_bound (β : Weights k) (j : Fin k) (honest : β j = 1) :
    Pr{let w ← draw k}[coeff β w = 0] ≤ (n : ℝ≥0∞)⁻¹ := by
  by_cases active : ∃ i : Fin k, i.val ≠ 1 ∧ β i ≠ 0
  · obtain ⟨i,random,nz⟩ := active
    unfold draw
    rw [← prEvent_uniformSample_fst (β := Scalar) (fun w => coeff β w = 0),
      ← prEvent_uniformSample_comp_of_bijective (permutes i)]
    refine prEvent_uniformSample_prod_le_of_forall_fst _ fun w => ?_
    have h := prEvent_uniformSample_apply_eq_le (varies β w i random nz) 0
    rw [Nat.card_eq_fintype_card, ZMod.card] at h
    exact h
  push Not at active
  have fixed : j.val = 1 := by
    by_contra ne
    exact one_ne_zero (honest.symm.trans (active j ne))
  have only (w) : coeff β w = 1 := by
    rw [coeff, Finset.sum_eq_single j]
    · simp [fixed,honest]
    · intro i _ ne
      have other : i.val ≠ 1 := fun eq => ne (Fin.ext (eq.trans fixed.symm))
      simp [active i other]
    · simp
  simp [only]

def solve (α β : Weights k) (adv : WeightFork.Adversary k) : ProbComp Scalar := do
  let w ← draw k
  extract α β w <$> adv w

/-- The program can depend on the weights and return its own tweak.
    It runs once, even when the honest signer occupies the second slot. -/
theorem bound (points : Fin k → Point) (j : Fin k) (α β : Weights k)
    (rep : Represents points j α β) (adv : WeightFork.Adversary k) :
    Pr{let w ← draw k; let z ← adv w}[wins points w z] ≤
      Pr{let x ← solve α β adv}[x • generator = points j] + (n : ℝ≥0∞)⁻¹ := by
  let run : ProbComp (Weights k × Scalar × Scalar) := do
    let w ← draw k
    let z ← adv w
    return (w,z)
  have split := prEvent_le_prEvent_add_prEvent_of_imp run
    (p := fun t => wins points t.1 t.2)
    (q := fun t => extract α β t.1 t.2 • generator = points j)
    (r := fun t => coeff β t.1 = 0)
    (fun _ ok nz => recover rep ok nz)
  have hide := EvalDistEq.bind_right (draw k) fun w =>
    OracleComp.EvalDistEq.map_const (adv w) w
  have bad : Pr{let t ← run}[coeff β t.1 = 0] ≤ (n : ℝ≥0∞)⁻¹ := by
    refine le_trans ?_ (zero_bound β j rep.2.1)
    simpa only [run,monad_norm,Function.comp_def] using (hide.prEvent_eq (fun w => coeff β w = 0)).le
  simpa only [run,solve,monad_norm,Function.comp_def] using split.trans (add_le_add le_rfl bad)

end
end P521.Spec.Security.MuSig.AffineFork
