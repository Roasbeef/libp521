import HDOracle
import VCVio.OracleComp.Constructions.UniformSelectMeasure
import VCVio.EvalDist.ProbabilityBounds

open scoped ENNReal

namespace P521.Spec.HDOracle

-- Sample the common randomness before the independent uniform seed.
-- This can include the attacker's coins, table, and replacement stream.
structure World where
  table : Profile
  spare : Stream
  adversary : Option Node → Probe

def baseline (w : World) : Bool × List Bytes :=
  run w.table (w.adversary (independentMaster w.spare))

def pair (w : World) (seed : Bytes) : Bool × Bool :=
  (masterGame w.table w.spare w.adversary seed,(baseline w).1)

variable {N : ℕ} {Ω : Type}

def experiment (setup : ProbComp Ω) (world : Ω → World)
    (seeds : List.Vector Bytes (N+1)) : ProbComp (Bool × Bool) :=
  setup >>= fun ω => (pair (world ω)) <$> ($! seeds : ProbComp Bytes)

theorem disagreement (setup : ProbComp Ω) (world : Ω → World)
    (seeds : List.Vector Bytes (N+1)) (k q : ℕ) (range : 32 ≤ k ∧ k ≤ 64)
    (width : ∀ seed ∈ seeds.toList, seed.size = k) (unique : seeds.toList.Nodup)
    (budget : ∀ ω, (baseline (world ω)).2.length ≤ q) :
    Pr{let b ← experiment setup world seeds}[b.1 ≠ b.2] ≤ (q : ℝ≥0∞) / (N+1) := by
  unfold experiment
  apply prEvent_bind_le_of_forall_le
  intro ω
  rw [prEvent_map, ProbComp.prEvent_uniformSelectListVector, List.countP_eq_length_filter]
  apply ENNReal.div_le_div_right
  apply Nat.cast_le.mpr
  have bound := master_bound (world ω).table (world ω).spare
    (world ω).adversary seeds.toList k range width unique
  exact bound.trans (budget ω)

-- The gap concerns the coupled table-reprogramming game, not arbitrary
-- instantiations of SHAKE. An ideal table and independent spare of the same
-- stream law give the usual consistent vs. independent challenge reading.
theorem master_advantage (setup : ProbComp Ω) (world : Ω → World)
    (seeds : List.Vector Bytes (N+1)) (k q : ℕ) (range : 32 ≤ k ∧ k ≤ 64)
    (width : ∀ seed ∈ seeds.toList, seed.size = k) (unique : seeds.toList.Nodup)
    (budget : ∀ ω, (baseline (world ω)).2.length ≤ q) :
    ENNReal.absDiff
      Pr{let b ← experiment setup world seeds}[b.1 = true]
      Pr{let b ← experiment setup world seeds}[b.2 = true] ≤ (q : ℝ≥0∞) / (N+1) := by
  have h := disagreement setup world seeds k q range width unique budget
  rw [ENNReal.absDiff_le_iff]
  constructor
  · refine le_trans ?_ (add_le_add le_rfl h)
    apply prEvent_le_prEvent_add_prEvent_of_imp
    intro b hb equal
    exact (Classical.not_not.mp equal).symm.trans hb
  · refine le_trans ?_ (add_le_add le_rfl h)
    apply prEvent_le_prEvent_add_prEvent_of_imp
    intro b hb equal
    exact (Classical.not_not.mp equal).trans hb

end P521.Spec.HDOracle

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HDOracle.disagreement, ``P521.Spec.HDOracle.master_advantage] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
