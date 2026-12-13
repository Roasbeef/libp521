import SchnorrUniform
import SchnorrRoute

/-! Reweight the first 66 bytes of selected XOF cells without changing
their trailing bytes or breaking replay at any requested prefix. -/
namespace P521.Spec.SchnorrRoute

open OracleComp OracleSpec Security
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def liftRaw (tail : Nat) : ProbComp (Raw tail) :=
  uniformLift >>= fun u => (fun v => (u,v)) <$> ($ᵗ Fin (256^tail))

theorem liftRaw_tv (tail : Nat) :
    letI : MeasurableSpace (Raw tail) := ⊤
    measureETVDist ($ᵗ Raw tail) (liftRaw tail) ≤ drawEpsilon := by
  let : MeasurableSpace (Raw tail) := ⊤
  let : MeasurableSpace ChallengeDraw := ⊤
  dsimp only [liftRaw]
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_pure_comp]
  exact (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans_eq uniformLift_tv

def liftRawImpl {D : Type} (tail : Nat) (on : D → Bool) :
    QueryImpl (D →ₒ Raw tail) ProbComp :=
  ⟨fun t => if on t then liftRaw tail else $ᵗ Raw tail⟩

private theorem liftRaw_same {D : Type} [DecidableEq D] (tail : Nat) (on : D → Bool)
    (q : D) (state : (D →ₒ Raw tail).QueryCache) (off : on q = false) :
    ((D →ₒ Raw tail).randomOracle q).run state = ((liftRawImpl tail on).withCaching q).run state := by
  cases h : state q with
  | none =>
    rw [randomOracle.run_eq,h,QueryImpl.withCaching_run_none _ h]
    simp [liftRawImpl,off,bind_pure_comp]
  | some u => rw [randomOracle.run_eq,h,QueryImpl.withCaching_run_some _ h]

theorem liftRaw_step {D : Type} [DecidableEq D] (tail : Nat) (on : D → Bool)
    (q : D) (c : (D →ₒ Raw tail).QueryCache) :
    letI : MeasurableSpace (Raw tail × (D →ₒ Raw tail).QueryCache) := ⊤
    measureETVDist (((D →ₒ Raw tail).randomOracle q).run c)
      (((liftRawImpl tail on).withCaching q).run c) ≤ drawEpsilon := by
  let : MeasurableSpace (Raw tail × (D →ₒ Raw tail).QueryCache) := ⊤
  let : MeasurableSpace (Raw tail) := ⊤
  cases h : c q with
  | some u =>
    rw [randomOracle.run_eq,h,QueryImpl.withCaching_run_some _ h,measureETVDist_self]
    exact zero_le
  | none =>
    by_cases hq : on q = true
    · rw [randomOracle.run_eq,h,QueryImpl.withCaching_run_none _ h]
      simp only [liftRawImpl,QueryImpl.mk_apply,hq,ite_true,bind_pure_comp]
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (liftRaw_tv tail)
    · rw [liftRaw_same tail on q c (Bool.eq_false_iff.mpr hq), measureETVDist_self]
      exact zero_le

def chargeRaw {D : Type} {tail : Nat} (on : D → Bool) :
    (unifSpec + (D →ₒ Raw tail)).Domain → Bool
  | .inl _ => false
  | .inr d => on d

theorem liftRaw_run {D : Type} [DecidableEq D] {α : Type} (tail : Nat) (on : D → Bool)
    (p : OracleComp (unifSpec + (D →ₒ Raw tail)) α) {q : ℕ}
    (bound : p.IsQueryBoundP (fun d => chargeRaw (tail := tail) on d = true) q) :
    letI : MeasurableSpace (α × (D →ₒ Raw tail).QueryCache) := ⊤
    measureETVDist ((simulateQ (D →ₒ Raw tail).romImpl p).run ∅)
      ((simulateQ (unifFwdImpl (D →ₒ Raw tail) + (liftRawImpl tail on).withCaching) p).run ∅)
      ≤ q * drawEpsilon := by
  let : MeasurableSpace (α × (D →ₒ Raw tail).QueryCache) := ⊤
  refine OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
    _ _ (fun d => chargeRaw (tail := tail) on d = true) ?_ ?_ p bound ∅
  · intro t h s
    cases t with
    | inl _ => cases h
    | inr d => exact liftRaw_step tail on d s
  · intro t h s 
    cases t with
    | inl _ => rfl
    | inr d => exact liftRaw_same tail on d s (Bool.eq_false_iff.mpr h)

end
end P521.Spec.SchnorrRoute
