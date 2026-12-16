import MuSigAffine
import MuSigWeightProfile
import MuSigDeTweak
import MuSigWeightDraw

/-!
First replay the challenge. The resulting program reports a logarithm
and the public offset for one designated roster. Next rerun that program
at two settings of the roster weights. The isolated scalar is the one
in Alice's slot, even when it is the fixed-weight slot.

This extraction experiment runs the real signing algorithm with d.
It is not yet an adversary in the one-more discrete log game.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Replay

open OracleComp OracleSpec SchnorrCurve AggregateFork MeasureTheory
open SchnorrRoute (Raw)
open FiatShamir
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {tail : Nat} {σ : Type}

local instance : UniformAnswerMeasure (Unit →ₒ Scalar) :=
  UniformAnswerMeasure.ofFiniteNonempty _
local instance : SampleableType Scalar := SampleableType.ofFintype _

def points (keys : List Bytes) (j : Fin keys.length) := lift (decodePoint keys[j])

theorem programmed_sum (sp : Profile) (keys : List Bytes) (distinct : keys.Nodup)
    (w : WeightFork.Weights keys.length) :
    weightedKeys (withWeights sp keys w) keys = WeightFork.sum (points keys) w := by
  rw [WeightFork.weightedKeys_eq_sum]
  exact congrArg (WeightFork.sum (points keys)) (funext (programmed_weight sp keys distinct w))

def attemptAt (keys : List Bytes) (sp : Profile) (d : Forgery.Key)
    (a : WeightFork.Weights keys.length → Opponent tail σ) (count : Nat) (w : WeightFork.Weights keys.length) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (Bytes →ₒ Raw tail).romImpl
    (trial (withWeights sp keys w) d (focus keys (a w)) count)).run ∅

def aggregateAt (keys : List Bytes) (sp : Profile) (d : Forgery.Key)
    (a : WeightFork.Weights keys.length → Opponent tail σ) (count q qOut : Nat) : WeightFork.Adversary keys.length :=
  fun w => simulateQ (QueryImpl.ofLift unifSpec ProbComp +
    uniformSampleImpl (spec := (Unit →ₒ Scalar)))
    (readLog <$> forks (withWeights sp keys w) d (focus keys (a w)) count q qOut)

private theorem at_weights (keys : List Bytes) (distinct : keys.Nodup)
    (sp : Profile) (d : Forgery.Key) (a : WeightFork.Weights keys.length → Opponent tail σ)
    (count q qOut : Nat) (cost : ∀ w, (a w).bounded sp.id q qOut) (w : WeightFork.Weights keys.length) :
    let Q := count*(q+1)+qOut
    let ε := Pr{let b ← attemptAt keys sp d a count w}[b = true] - ↑(Q+1)*drawEpsilon
    ε * (ε / (Q+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let z ← aggregateAt keys sp d a count q qOut w}[WeightFork.wins (points keys) w z] := by
  intro Q ε
  apply le_trans _ ((Fork.simulateQ_uniformImpl_evalDistEq
    (readLog <$> forks (withWeights sp keys w) d (focus keys (a w)) count q qOut)).prEvent_eq
      (WeightFork.wins (points keys) w)).symm.le
  have eq : WeightFork.wins (points keys) w = fun z =>
      (z.1-z.2) • generator = weightedKeys (withWeights sp keys w) keys := by
    rw [programmed_sum sp keys distinct]
    rfl
  rw [eq]
  unfold ε attemptAt
  rw [prEvent_map]
  exact focused_bound keys (withWeights sp keys w) d (a w) count q qOut (cost w)

/-- Average over the weights before squaring the challenge replay
    bound. A low success rate on particular weights is allowed. -/
theorem average_bound (keys : List Bytes) (distinct : keys.Nodup)
    (sp : Profile) (d : Forgery.Key)
    (a : WeightFork.Weights keys.length → Opponent tail σ)
    (count q qOut : Nat) (cost : ∀ w, (a w).bounded sp.id q qOut) :
    let Q := count*(q+1)+qOut
    let ε := Pr{let b ← WeightFork.draw keys.length >>= attemptAt keys sp d a count}[b = true] -
      ↑(Q+1)*drawEpsilon
    ε * (ε / (Q+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let w ← WeightFork.draw keys.length
         let z ← aggregateAt keys sp d a count q qOut w}[WeightFork.wins (points keys) w z] := by
  let : MeasurableSpace (WeightFork.Weights keys.length) := ⊤
  intro Q ε
  let draw := WeightFork.draw keys.length
  let win := fun w => Pr{let b ← attemptAt keys sp d a count w}[b = true]
  let loss := ↑(Q+1)*drawEpsilon
  let acc := fun w => win w - loss
  have le : ε ≤ ∫⁻ w, acc w ∂𝒟[draw] := by
    apply tsub_le_iff_right.mpr
    rw [prEvent_bind_eq_lintegral_of_discrete]
    have gap (w) : win w ≤ acc w + loss := tsub_le_iff_right.mp le_rfl
    refine (lintegral_mono gap).trans ?_
    rw [lintegral_add_left Measurable.of_discrete,lintegral_const]
    exact add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
  refine (mul_le_mul' le (tsub_le_tsub_right (ENNReal.div_le_div_right le _) _)).trans ?_
  rw [prEvent_bind_of_discrete]
  exact OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete draw acc _ _ _
    (fun _ => (tsub_le_self).trans (prEvent_le_one _))
    (at_weights keys distinct sp d a count q qOut cost)

/-- The weight sampler now reduces independent 66-byte inputs. The
    statistical cost counts even the ignored second coordinate. -/
theorem reduced_average_bound (keys : List Bytes) (distinct : keys.Nodup)
    (sp : Profile) (d : Forgery.Key)
    (a : WeightFork.Weights keys.length → Opponent tail σ)
    (count q qOut : Nat) (cost : ∀ w, (a w).bounded sp.id q qOut) :
    let Q := count*(q+1)+qOut
    let ε := Pr{let b ← WeightFork.reducedDraw keys.length >>= attemptAt keys sp d a count}[b = true] -
      ↑keys.length*drawEpsilon - ↑(Q+1)*drawEpsilon
    ε * (ε / (Q+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let w ← WeightFork.draw keys.length
         let z ← aggregateAt keys sp d a count q qOut w}[WeightFork.wins (points keys) w z] := by
  intro Q ε
  have h := tsub_le_iff_right.mpr
    (WeightFork.reduced_bound (attemptAt keys sp d a count) (· = true))
  have cut := tsub_le_tsub_right h (↑(Q+1)*drawEpsilon)
  exact (mul_le_mul' cut (tsub_le_tsub_right (ENNReal.div_le_div_right cut _) _)).trans
      (average_bound keys distinct sp d a count q qOut cost)

theorem slot_point (keys : List Bytes) (d : Forgery.Key) (j : Fin keys.length)
    (slot : keys[j] = pack (base d.val.val)) : points keys j = d.val • generator := by
  unfold points
  rw [slot]
  have wire := generator_raw _ d.property
  rw [← encode_bytes] at wire
  obtain ⟨k,code,bytes⟩ := Option.map_eq_some_iff.mp wire
  rw [← bytes,decodePoint_ok,← code,lift_encode]

theorem individual_bound (keys : List Bytes) (distinct : keys.Nodup)
    (sp : Profile) (d : Forgery.Key) (j : Fin keys.length)
    (slot : keys[j] = pack (base d.val.val))
    (a : WeightFork.Weights keys.length → Opponent tail σ)
    (count q qOut : Nat) (cost : ∀ w, (a w).bounded sp.id q qOut) :
    let Q := count*(q+1)+qOut
    let ε := Pr{let b ← WeightFork.draw keys.length >>= attemptAt keys sp d a count}[b = true] -
      ↑(Q+1)*drawEpsilon
    (ε * (ε / (Q+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹))^2 ≤
      Pr{let x ← WeightFork.solve j (aggregateAt keys sp d a count q qOut)}[x = d.val] +
        (↑(n-1) : ℝ≥0∞)⁻¹ := by
  have pk := slot_point keys d j slot
  have h := WeightFork.bound (points keys) j (aggregateAt keys sp d a count q qOut)
  simp only [pk,generator_bijective.injective.eq_iff] at h
  exact (pow_le_pow_left₀ (by positivity)
    (average_bound keys distinct sp d a count q qOut cost) 2).trans h

theorem reduced_individual_bound (keys : List Bytes) (distinct : keys.Nodup)
    (sp : Profile) (d : Forgery.Key) (j : Fin keys.length)
    (slot : keys[j] = pack (base d.val.val))
    (a : WeightFork.Weights keys.length → Opponent tail σ)
    (count q qOut : Nat) (cost : ∀ w, (a w).bounded sp.id q qOut) :
    let Q := count*(q+1)+qOut
    let ε := Pr{let b ← WeightFork.reducedDraw keys.length >>= attemptAt keys sp d a count}[b = true] -
      ↑keys.length*drawEpsilon - ↑(Q+1)*drawEpsilon
    (ε * (ε / (Q+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹))^2 ≤
      Pr{let x ← WeightFork.solve j (aggregateAt keys sp d a count q qOut)}[x = d.val] +
        (↑(n-1) : ℝ≥0∞)⁻¹ := by
  have pk := slot_point keys d j slot
  have h := WeightFork.bound (points keys) j (aggregateAt keys sp d a count q qOut)
  simp only [pk,generator_bijective.injective.eq_iff] at h
  exact (pow_le_pow_left₀ (by positivity)
    (reduced_average_bound keys distinct sp d a count q qOut cost) 2).trans h

/-- With representations in the two-point basis fixed before the
    weights, one challenge fork suffices. The supplied representations
    use only the generator and the honest key, with no nonce terms. -/
theorem affine_bound (keys : List Bytes) (distinct : keys.Nodup)
    (sp : Profile) (d : Forgery.Key) (j : Fin keys.length)
    (slot : keys[j] = pack (base d.val.val))
    (α β : WeightFork.Weights keys.length) (rep : AffineFork.Represents (points keys) j α β)
    (a : WeightFork.Weights keys.length → Opponent tail σ)
    (count q qOut : Nat) (cost : ∀ w, (a w).bounded sp.id q qOut) :
    let Q := count*(q+1)+qOut
    let ε := Pr{let b ← WeightFork.reducedDraw keys.length >>= attemptAt keys sp d a count}[b = true] -
      ↑keys.length*drawEpsilon - ↑(Q+1)*drawEpsilon
    ε * (ε / (Q+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let x ← AffineFork.solve α β (aggregateAt keys sp d a count q qOut)}[x = d.val] +
        (n : ℝ≥0∞)⁻¹ := by
  have h := AffineFork.bound (points keys) j α β rep (aggregateAt keys sp d a count q qOut)
  simp only [slot_point keys d j slot,generator_bijective.injective.eq_iff] at h
  exact (reduced_average_bound keys distinct sp d a count q qOut cost).trans h

end
end P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Replay
