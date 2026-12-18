import P521WideChallenge
import VCVio.OracleComp.Constructions.UniformPreimage
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
Changing a fresh wide XOF output to a uniform scalar need not erase
the raw bytes an adversary is allowed to see. Draw a uniform
preimage of the scalar and cache that byte string. Its distance from
a wide uniform draw is exactly the distance for the scalar alone.
-/
namespace P521.Spec.Security

open OracleComp OracleSpec OracleComp.UniformPreimage
open scoped ENNReal

set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048

noncomputable section

local instance : NeZero n := ⟨by decide⟩
local instance : SampleableType (ZMod n) := SampleableType.ofFintype _
local instance : MeasurableSpace (ZMod n) := ⊤
local instance : MeasurableSingletonClass (ZMod n) := ⟨fun _ => trivial⟩
local instance : MeasurableSpace ChallengeDraw := ⊤

theorem reducedChallenge_surj : Function.Surjective reducedChallenge := by
  intro c
  refine ⟨⟨c.val,c.val_lt.trans (by decide)⟩,?_⟩
  rw [reducedChallenge_eq,Nat.mod_eq_of_lt (c.val_lt.trans (by decide : n < 2^521))]
  exact ZMod.natCast_zmod_val c

def liftChallenge (c : ZMod n) : ProbComp ChallengeDraw :=
  sampleUniformPreimage reducedChallenge c (preimage_nonempty _ reducedChallenge_surj c)

theorem liftChallenge_sound (c : ZMod n) (u : ChallengeDraw)
    (has : u ∈ support (liftChallenge c)) : reducedChallenge u = c :=
  mem_support_sampleUniformPreimage _ _ _ has

def uniformLift : ProbComp ChallengeDraw := ($ᵗ ZMod n) >>= liftChallenge

def drawEpsilon : ℝ≥0∞ :=
  ((2^521 % n * (n - 2^521 % n) : ℕ) : ℝ≥0∞) / (n * (2^521 : ℕ))

theorem uniformLift_tv :
    measureETVDist ($ᵗ ChallengeDraw) uniformLift = drawEpsilon := by
  have h := discreteTVDist_bind_sampleUniformPreimage_uniform_eq_discreteTVDist_map
    reducedChallenge reducedChallenge_surj
  have h' := congrArg ENNReal.ofReal h
  rw [ofReal_discreteTVDist_eq,ofReal_discreteTVDist_eq] at h'
  exact (measureETVDist_comm _ _).trans (h'.trans challenge_tv)

-- The replacement selects *addresses*, never the output or whether
-- the external adversary used a raw versus a typed interface.
-- Repeat hits do not draw again in either world.
def reweighted {D : Type} (on : D → Bool) : QueryImpl (D →ₒ ChallengeDraw) ProbComp :=
  ⟨fun t => if on t then uniformLift else $ᵗ ChallengeDraw⟩

private theorem same_on_hit {D : Type} [DecidableEq D] (on : D → Bool)
    {q : D} {c : (D →ₒ ChallengeDraw).QueryCache} {u : ChallengeDraw}
    (hit : c q = some u) :
    (((D →ₒ ChallengeDraw).randomOracle q).run c) =
      ((reweighted on).withCaching q).run c := by
  rw [randomOracle.run_eq, hit, QueryImpl.withCaching_run_some _ hit]

private theorem same_on_other {D : Type} [DecidableEq D] (on : D → Bool)
    (q : D) (c : (D →ₒ ChallengeDraw).QueryCache) (off : on q = false) :
    (((D →ₒ ChallengeDraw).randomOracle q).run c) =
      ((reweighted on).withCaching q).run c := by
  cases h : c q with
  | some u => exact same_on_hit on h
  | none =>
    rw [randomOracle.run_eq, h, QueryImpl.withCaching_run_none _ h]
    simp [reweighted,off,bind_pure_comp]

theorem reweighted_step {D : Type} [DecidableEq D] (on : D → Bool)
    (q : D) (c : (D →ₒ ChallengeDraw).QueryCache) :
    let : MeasurableSpace (ChallengeDraw × (D →ₒ ChallengeDraw).QueryCache) := ⊤
    measureETVDist (((D →ₒ ChallengeDraw).randomOracle q).run c)
      (((reweighted on).withCaching q).run c) ≤ drawEpsilon := by
  let : MeasurableSpace (ChallengeDraw × (D →ₒ ChallengeDraw).QueryCache) := ⊤
  dsimp only
  cases h : c q with
  | some u => rw [same_on_hit on h, measureETVDist_self]; exact zero_le
  | none =>
    by_cases hq : on q = true
    · rw [randomOracle.run_eq, h, QueryImpl.withCaching_run_none _ h]
      simp only [reweighted, QueryImpl.mk_apply, hq, ite_true, bind_pure_comp]
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans_eq uniformLift_tv
    · rw [same_on_other on q c (Bool.eq_false_iff.mpr hq), measureETVDist_self]
      exact zero_le

def chargeWide {D : Type} (on : D → Bool) :
    (unifSpec + (D →ₒ ChallengeDraw)).Domain → Bool
  | .inl _ => false
  | .inr d => on d

theorem reweighted_run {D : Type} [DecidableEq D] {α : Type} (on : D → Bool)
    (p : OracleComp (unifSpec + (D →ₒ ChallengeDraw)) α) {q : ℕ}
    (bound : p.IsQueryBoundP (fun d => chargeWide on d = true) q) :
    let : MeasurableSpace (α × (D →ₒ ChallengeDraw).QueryCache) := ⊤
    measureETVDist ((simulateQ (D →ₒ ChallengeDraw).romImpl p).run ∅)
      ((simulateQ (unifFwdImpl (D →ₒ ChallengeDraw) + (reweighted on).withCaching) p).run ∅) ≤ q * drawEpsilon := by
  let : MeasurableSpace (α × (D →ₒ ChallengeDraw).QueryCache) := ⊤
  dsimp only
  refine OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
    _ _ (fun d => chargeWide on d = true) ?_ ?_ p bound ∅
  · intro t h s
    cases t with
    | inl _ => cases h
    | inr d => exact reweighted_step on d s
  · intro t h s
    cases t with
    | inl _ => rfl
    | inr d => exact same_on_other on d s (Bool.eq_false_iff.mpr h)

end
end P521.Spec.Security
