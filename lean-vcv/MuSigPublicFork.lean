import MuSigIndividual
import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-!
With zero signing moves the reservation game needs only the packed public
key. The opponent fixes the ordered roster after seeing that key. It can
then probe the raw oracle and select the tweaks, message and signature.
The weights are separate scalar inputs. Only the challenge shares the
raw oracle with the verifier.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Replay.PublicFork

open OracleComp OracleSpec SchnorrCurve AggregateFork MeasureTheory DiffieHellman
open SchnorrRoute (Raw)
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

local instance : UniformAnswerMeasure (Unit →ₒ Scalar) :=
  UniformAnswerMeasure.ofFiniteNonempty _
local instance : SampleableType Scalar := SampleableType.ofFintype _

structure Plan (tail : Nat) (pk : Bytes) where
  keys : List Bytes
  j : Fin keys.length
  slot : keys[j] = pk
  distinct : keys.Nodup
  output : WeightFork.Weights keys.length → OracleComp (Source tail) Output

variable {tail : Nat} {pk : Bytes}

/-- This adapter provides the output computation for an empty history.
    The reservation game never calls its move function. -/
private def player (p : Plan tail pk) (w : WeightFork.Weights p.keys.length) : Opponent tail Unit :=
  ⟨(),fun _ _ => pure (.publish,()),fun _ _ => p.output w⟩

private theorem cost {p : Plan tail pk} {id : String} {qOut : Nat}
    (budget : ∀ w, (p.output w).IsQueryBoundP (charge id tail) qOut)
    (w : WeightFork.Weights p.keys.length) :
    (player p w).bounded id 0 qOut :=
  ⟨by simp [player],fun _ _ => budget w⟩

def attempt (sp : Profile) (p : Plan tail pk) (w : WeightFork.Weights p.keys.length) :
    ProbComp Bool :=
  let s := withWeights sp p.keys w
  let program := do
    let out ← (focus p.keys (player p w)).output [] ()
    checkOutput tail s pk [] out
  Prod.fst <$> (simulateQ (Bytes →ₒ Raw tail).romImpl program).run ∅

def submission (sp : Profile) (p : Plan tail pk) (w : WeightFork.Weights p.keys.length) :
    BytesProgram tail := do
  let out ← (focus p.keys (player p w)).output [] ()
  return (eligible (withWeights sp p.keys w) pk [] out).map (Submission.mk out)

def aggregate (sp : Profile) (p : Plan tail pk) (qOut : Nat) :
    WeightFork.Adversary p.keys.length := fun w =>
  simulateQ (QueryImpl.ofLift unifSpec ProbComp + uniformSampleImpl (spec := (Unit →ₒ Scalar)))
    (readLog <$> replay (wrap (compile sp.id (submission sp p w))) qOut)

private theorem attempt_eq (sp : Profile) (d : Forgery.Key) (p : Plan tail (pack (base d.val.val))) :
    attemptAt p.keys sp d (player p) 0 = attempt sp p := by
  funext w
  simp only [attemptAt, trial, sessions, pure_bind, attempt, focus, player]

private theorem aggregate_eq (sp : Profile) (d : Forgery.Key) (p : Plan tail (pack (base d.val.val)))
    (qOut : Nat) :
    aggregateAt p.keys sp d (player p) 0 0 qOut = aggregate sp p qOut := by
  funext w
  simp only [aggregateAt, forks, submit, sessions, pure_bind, aggregate, submission, focus, player,
    zero_mul, zero_add]
  rfl

abbrev Choose (tail : Nat) := (pk : Bytes) → Plan tail pk

/-- The uniform scalar may be zero in the VCVio discrete log game.
    The identity has no packed key, so that case yields no forgery. -/
def play (sp : Profile) (choose : Choose tail) (key : Point) : ProbComp Bool :=
  match raw key with
  | none => pure false
  | some pk => WeightFork.reducedDraw (choose pk).keys.length >>= attempt sp (choose pk)

def game (sp : Profile) (choose : Choose tail) : ProbComp Bool := do
  let x ← $ᵗ Scalar
  play sp choose (x • generator)

/-- The solver receives the honest point. It makes no signing requests. -/
def solver (sp : Profile) (choose : Choose tail) (qOut : Nat) : DLogAdversary Scalar Point :=
  fun _ key =>
    match raw key with
    | none => pure 0
    | some pk => WeightFork.solve (choose pk).j (aggregate sp (choose pk) qOut)

private theorem per_key (sp : Profile) (choose : Choose tail) (maxKeys qOut : Nat)
    (size : ∀ pk, (choose pk).keys.length ≤ maxKeys)
    (budget : ∀ pk w, ((choose pk).output w).IsQueryBoundP (charge sp.id tail) qOut)
    (x : Scalar) :
    let ε := Pr{let b ← play sp choose (x • generator)}[b = true] -
      (↑maxKeys*drawEpsilon + ↑(qOut+1)*drawEpsilon)
    (ε * (ε / (qOut+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹))^2 ≤
      Pr{let y ← solver sp choose qOut generator (x • generator)}[y = x] +
        (↑(n-1) : ℝ≥0∞)⁻¹ := by
  by_cases nz : x = 0
  · subst x
    have identity : raw (0 : Point) = none := rfl
    simp [play,zero_smul Scalar generator,identity]
  let d : Forgery.Key := ⟨x,nz⟩
  let p := choose (pack (base d.val.val))
  have h := reduced_individual_bound p.keys p.distinct sp d p.j p.slot (player p) 0 0 qOut
    (cost (p := p) (budget _))
  rw [attempt_eq, aggregate_eq] at h
  simp only [zero_mul,zero_add] at h
  simp only [play, solver, generator_raw _ nz, ← tsub_tsub]
  have le : (p.keys.length : ℝ≥0∞)*drawEpsilon ≤ ↑maxKeys*drawEpsilon :=
    mul_le_mul' (Nat.cast_le.mpr (size _)) le_rfl
  refine le_trans ?_ h
  apply pow_le_pow_left₀ (by positivity)
  have dec := tsub_le_tsub_right (tsub_le_tsub_left le
    (Pr{let b ← WeightFork.reducedDraw p.keys.length >>= attempt sp p}[b = true]))
    (↑(qOut+1)*drawEpsilon)
  exact mul_le_mul' dec (tsub_le_tsub_right (ENNReal.div_le_div_right dec _) _)

/-- The roster may depend on the packed key. Average over VCVio's
    uniform scalar, with no signing queries or auxiliary logarithms. -/
theorem dlog_bound (sp : Profile) (choose : Choose tail) (maxKeys qOut : Nat)
    (size : ∀ pk, (choose pk).keys.length ≤ maxKeys)
    (budget : ∀ pk w, ((choose pk).output w).IsQueryBoundP (charge sp.id tail) qOut) :
    let ε := Pr{let b ← game sp choose}[b = true] -
      (↑maxKeys*drawEpsilon + ↑(qOut+1)*drawEpsilon)
    (ε * (ε / (qOut+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹))^2 ≤
      Pr{let b ← dlogExperiment generator (solver sp choose qOut)}[b = true] +
        (↑(n-1) : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace Scalar := ⊤
  intro ε
  let draw : ProbComp Scalar := $ᵗ Scalar
  let win := fun x : Scalar => Pr{let b ← play sp choose (x • generator)}[b = true]
  let loss := ↑maxKeys*drawEpsilon + ↑(qOut+1)*drawEpsilon
  let acc := fun x => win x - loss
  let fork := fun x => acc x * (acc x / (qOut+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹)
  let solved := fun x : Scalar =>
    Pr{let y ← solver sp choose qOut generator (x • generator)}[y = x]
  have avg : ε ≤ ∫⁻ x, acc x ∂𝒟[draw] := by
    apply tsub_le_iff_right.mpr
    rw [game,prEvent_bind_eq_lintegral_of_discrete]
    have gap (x) : win x ≤ acc x + loss := tsub_le_iff_right.mp le_rfl
    refine (lintegral_mono gap).trans ?_
    rw [lintegral_add_left Measurable.of_discrete,lintegral_const]
    exact add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
  have first : ε * (ε / (qOut+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤ ∫⁻ x, fork x ∂𝒟[draw] := by
    refine (mul_le_mul' avg (tsub_le_tsub_right (ENNReal.div_le_div_right avg _) _)).trans ?_
    exact OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete draw acc fork _ _
      (fun _ => (tsub_le_self).trans (prEvent_le_one _)) (fun _ => le_rfl)
  have second : (∫⁻ x, fork x ∂𝒟[draw]) ^ 2 ≤ ∫⁻ x, fork x ^ 2 ∂𝒟[draw] :=
    ENNReal.sq_lintegral_le_lintegral_sq Measurable.of_discrete.aemeasurable
  refine (pow_le_pow_left₀ (by positivity) first 2).trans (second.trans ?_)
  have step (x) : fork x ^ 2 ≤ solved x + (↑(n-1) : ℝ≥0∞)⁻¹ :=
    per_key sp choose maxKeys qOut size budget x
  refine (lintegral_mono step).trans ?_
  rw [lintegral_add_left Measurable.of_discrete,lintegral_const]
  refine add_le_add ?_ (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
  rw [dlogExperiment,prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_mono fun x => ?_
  simp only [solved,monad_norm,Function.comp_def,decide_eq_true_eq]
  exact le_rfl

end
end P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Replay.PublicFork
