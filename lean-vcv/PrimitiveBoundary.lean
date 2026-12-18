import SchnorrPrefixNonce
import HDWidth

/-!
A fixed public expansion and the first read of a random XOF cell
give different distributions. The comparison uses a single public
request and no secret inputs.
-/
namespace P521.Spec.Security.PrimitiveBoundary

open OracleComp OracleSpec SchnorrRoute TwoRoleOracle
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 2048

def fresh (tail : Nat) (address : Bytes) : ProbComp Bytes :=
  (simulateQ rawBare (askPrefix (tail := tail) false address 66)).run' ∅

private theorem fresh_event (tail : Nat) (address : Bytes) (test : Bytes → Prop) :
    Pr{let b ← fresh tail address}[test b] =
      Pr{let d ← $ᵗ Draw}[test (be 66 d.val)] := by
  simp only [fresh,askPrefix,HasQuery.query,simulateQ_map,simulateQ_spec_query,
    rawBare,QueryImpl.add_apply_inr,bare,StateT.run'_eq,StateT.run_map,randomOracle.run_eq,
    QueryCache.empty_apply,prEvent_map,scalarPrefix]
  simp only [SampleableType.uniformSample_prod_eq_bind,monad_norm,Function.comp_def]
  apply prEvent_bind_congr_of_support
  intro d _
  exact OracleComp.prEvent_bind_const _ _

/-- Every fixed 66-byte string, including those with leading zeros,
    occurs with the same probability on a fresh read. -/
theorem fresh_match (tail : Nat) (address prediction : Bytes) (width : prediction.size = 66) :
    Pr{let b ← fresh tail address}[b = prediction] = 1 / (256^66 : ℕ) := by
  let d : Draw := ⟨num prediction,by simpa only [width] using num_bound prediction⟩
  have code (x : Draw) : be 66 x.val = prediction ↔ x = d := by
    constructor
    · intro h
      apply Fin.ext
      exact (Triple.num_be _ _ x.isLt).symm.trans (congrArg num h)
    · rintro rfl
      simpa only [width] using Triple.be_num prediction
  rw [fresh_event]
  simp only [code,SampleableType.prEvent_uniformSample_eq_singleton,Draw,Fintype.card_fin,one_div]

private theorem pure_distance (prediction : Bytes) (ideal : ProbComp Bytes) :
    letI : MeasurableSpace Bytes := ⊤
    measureETVDist (pure prediction) ideal = 1 - Pr{let b ← ideal}[b = prediction] := by
  classical
  let : MeasurableSpace Bytes := ⊤
  apply le_antisymm
  · refine iSup_le fun A => ?_
    have event (m : ProbComp Bytes) : 𝒟[m] A.val = Pr{let b ← m}[b ∈ A.val] := by
      rw [prEvent_eq_evalDist_of_discrete, Set.ofPred_mem_eq]
    rw [event,event,prEvent_pure]
    apply ENNReal.absDiff_le_iff.mpr
    by_cases h : prediction ∈ A.val
    · rw [ite_eq_left h]
      constructor
      · have lower := prEvent_mono ideal (· = prediction) (· ∈ A.val) (by rintro b rfl; exact h)
        exact (tsub_le_iff_left.mp le_rfl).trans (add_le_add lower le_rfl)
      · exact (prEvent_le_one _).trans le_self_add
    · rw [ite_eq_right h,zero_add]
      refine ⟨zero_le,?_⟩
      have total := prEvent_add_prEvent_not_eq_prEvent_true ideal (· = prediction)
      rw [prEvent_true_eq_one] at total
      have fin : Pr{let b ← ideal}[b = prediction] < ⊤ := (prEvent_le_one _).trans_lt (by simp)
      rw [← total,ENNReal.add_sub_cancel_left fin.ne]
      exact prEvent_mono ideal _ _ (by rintro b hb rfl; exact h hb)
  · apply tsub_le_iff_left.mpr
    have bound := prEvent_le_prEvent_add_measureETVDist (pure prediction) ideal
      (· = prediction) Measurable.of_discrete
    simpa [prEvent_pure] using bound

/-- Use the same public all-zero auxiliary input for both experiments. -/
def address := auxAddress shake.id ⟨be 32 0,by simp [be]⟩

def prediction := derive shake 66 "schnorr/aux" [be 32 0]

def concrete : ProbComp Bytes := pure (shake256 address 66)

/-- A local evaluation of the public expansion predicts the concrete
    answer exactly. The ideal cell is still fresh at the time of the read. -/
theorem shake_match (tail : Nat) :
    Pr{let b ← concrete}[b = prediction] = 1 ∧
    Pr{let b ← fresh tail address}[b = prediction] = 1 / (256^66 : ℕ) := by
  have same : prediction = shake256 address 66 :=
    derive_eq shake 66 "schnorr/aux" [be 32 0]
  rw [same]
  exact ⟨by simp [concrete],fresh_match _ _ _ (shake_size _ _)⟩

/-- This single public observation already rules out a small statistical
    distance bound that covers all programs. It says nothing about the
    success of a forger in a particular protocol. -/
theorem shake_distance (tail : Nat) :
    letI : MeasurableSpace Bytes := ⊤
    measureETVDist concrete (fresh tail address) = 1 - 1 / (256^66 : ℕ) := by
  rw [concrete,pure_distance,fresh_match _ _ _ (shake_size _ _)]

end
end P521.Spec.Security.PrimitiveBoundary
