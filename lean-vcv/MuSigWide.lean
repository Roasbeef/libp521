import MuSigProfile
import VCVio.EvalDist.Inequalities
import VCVio.OracleComp.Coercions.SubSpec.Measure

/-!
The live signer, player and verifier see only scalar answers here.
Draw 98 bytes on each new challenge address and reduce modulo n.
Switch to uniform scalar answers before replay, charging the whole
first execution once. The transcript still uses the real signer.
-/
namespace P521.Spec.Security.MuSig.Live

open OracleComp OracleSpec SchnorrCurve FiatShamir AggregateFork
open scoped ENNReal
open MeasureTheory
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

local instance : UniformAnswerMeasure (Unit →ₒ Scalar) :=
  UniformAnswerMeasure.ofFiniteNonempty _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : MeasurableSpace Scalar := ⊤
local instance : MeasurableSingletonClass Scalar := ⟨fun _ => trivial⟩

abbrev Table := Fork.SimState Bytes Commitment Scalar
abbrev Coins := OracleComp (Fork.wrappedSpec Scalar)

def wideDraw : Coins Scalar :=
  liftComp (reducedChallenge <$> ($ᵗ ChallengeDraw)) (Fork.wrappedSpec Scalar)

theorem wide_distance :
    measureETVDist wideDraw (Fork.wrappedChallengeQuery Scalar) = drawEpsilon := by
  unfold measureETVDist wideDraw Fork.wrappedChallengeQuery
  rw [evalDist_liftComp_uniform,evalDist_liftM_query_uniform (spec := Fork.wrappedSpec Scalar) (.inr ())]
  have dist := challenge_tv
  rw [measureETVDist,SampleableType.evalDist_uniformSample] at dist
  exact dist

/-- Keep both the cache and the order of first reads. Only a miss
    changes how the scalar is sampled. -/
def wideOracle : QueryImpl (Bytes × Commitment →ₒ Scalar) (StateT Table Coins) :=
  ⟨fun t st => match st.1 t with
    | some e => pure (e,st)
    | none => (fun e => (e,st.1.cacheQuery t e,st.2 ++ [t])) <$> wideDraw⟩

abbrev wideHandler := Fork.unifForward Bytes Commitment Scalar + wideOracle

private theorem wide_step (t : Bytes × Commitment) (st : Table) :
    letI : MeasurableSpace (Scalar × Table) := ⊤
    measureETVDist ((wideOracle t).run st)
      ((Fork.roImpl Bytes Commitment Scalar t).run st) ≤ drawEpsilon := by
  let : MeasurableSpace (Scalar × Table) := ⊤
  rcases st with ⟨cache,log⟩
  cases hit : cache t with
  | some e =>
    rw [Fork.roImpl_run_some Bytes t cache log e hit]
    simp [wideOracle,StateT.run,hit,measureETVDist_self]
  | none =>
    rw [Fork.roImpl_run_none Bytes t cache log hit,bind_pure_comp]
    simp only [wideOracle,QueryImpl.mk_apply,StateT.run,hit]
    exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans_eq wide_distance

variable {sp : Profile} {pk : Bytes}

def wideGame (p : Program sp pk) : Coins Bool :=
  Prod.fst <$> (simulateQ wideHandler (p >>= check)).run (∅,[])

theorem wide_gap (p : Program sp pk) (q : Nat) (budget : nmaHashQueryBound Bytes p q) :
    Pr{let b ← wideGame p}[b = true] ≤
      Pr{let x ← main (wrap p)}[x.verified = true] + ↑(q+1) * drawEpsilon := by
  have cost : nmaHashQueryBound Bytes (p >>= check) (q+1) := by
    apply nmaHashQueryBound_bind Bytes budget
    rintro (_ | c) <;> simp [check,nmaHashQueryBound]
  let : MeasurableSpace (Bool × Table) := ⊤
  have tv : measureETVDist ((simulateQ wideHandler (p >>= check)).run (∅,[]))
      ((simulateQ handler (p >>= check)).run (∅,[])) ≤ ↑(q+1) * drawEpsilon := by
    unfold nmaHashQueryBound at cost
    refine OracleComp.ProgramLogic.Relational.measureETVDist_simulateQ_run_le_queryBoundP_mul
      wideHandler handler _ ?_ ?_
      (p >>= check) cost (∅,[])
    · rintro (i | t) h st
      · contradiction
      · exact wide_step t st
    · rintro (i | t) h st
      · rfl
      · exact (h rfl).elim
  have eq := congrArg (fun c : Coins Bool => Pr{let b ← c}[b = true]) (check_managed p)
  simp only [prEvent_map] at eq
  rw [wideGame,prEvent_map,← eq]
  exact (prEvent_le_prEvent_add_measureETVDist _ _ (fun z => z.1 = true)
    Measurable.of_discrete).trans (add_le_add le_rfl tv)


/-- Transfer the success probability of the live wide-draw experiment
    to the uniform fork. The fork itself still uses uniform scalars. -/
theorem wide_live_bound (nonce : NonceAlgorithm) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Player sp) (steps q qOut : Nat) (budget : a.bounded q qOut) :
    let p := program nonce sp d scope a steps
    let queries := steps*(q+1)+qOut
    let ε := Pr{let b ← wideGame p}[b = true] - ↑(queries+1) * drawEpsilon
    ε * (ε / (queries + 1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let result ← replay (wrap p) queries}[success result ∧
        ∃ x y, result = some (x,y) ∧ recorded nonce sp d scope a steps x ∧
          recorded nonce sp d scope a steps y] := by
  intro p queries ε
  have le : ε ≤ Pr{let x ← main (wrap p)}[x.verified = true] :=
    tsub_le_iff_right.mpr (wide_gap p queries (program_cost _ _ _ _ _ _ _ _ budget))
  exact (mul_le_mul' le (tsub_le_tsub_right (ENNReal.div_le_div_right le _) _)).trans
    (live_bound nonce sp d scope a steps q qOut budget)

abbrev Bounded (sp : Profile) (q qOut : Nat) := {a : Player sp // a.bounded q qOut}

/-- Draw the nonzero key first. The player may use its public encoding
    to choose a strategy and fix private coins for the whole run. -/
def setup (keys : ProbComp Forgery.Key) {q qOut : Nat}
    (choose : Bytes → ProbComp (Bounded sp q qOut)) :
    ProbComp (Forgery.Key × Bounded sp q qOut) := do
  let d ← keys
  let a ← choose (pack (base d.val.val))
  return (d,a)

/-- Average over keys and player choices before applying the
    quadratic replay bound. Both paths keep the same sampled setup. -/
theorem averaged_bound (nonce : NonceAlgorithm) (sp : Profile) (scope : Scope)
    (steps q qOut : Nat) (keys : ProbComp Forgery.Key)
    (choose : Bytes → ProbComp (Bounded sp q qOut)) :
    letI : MeasurableSpace (Forgery.Key × Bounded sp q qOut) := ⊤
    let queries := steps*(q+1)+qOut
    let p := fun x : Forgery.Key × Bounded sp q qOut => program nonce sp x.1 scope x.2.val steps
    let ε := (∫⁻ x, Pr{let b ← wideGame (p x)}[b = true] ∂𝒟[setup keys choose]) -
      ↑(queries+1) * drawEpsilon
    ε * (ε / (queries + 1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      ∫⁻ x, Pr{let result ← replay (wrap (p x)) queries}[success result ∧
        ∃ u v, result = some (u,v) ∧ recorded nonce sp x.1 scope x.2.val steps u ∧
          recorded nonce sp x.1 scope x.2.val steps v] ∂𝒟[setup keys choose] := by
  let : MeasurableSpace (Forgery.Key × Bounded sp q qOut) := ⊤
  intro queries p ε
  let acc := fun x => Pr{let t ← main (wrap (p x))}[t.verified = true]
  have le : ε ≤ ∫⁻ x, acc x ∂𝒟[setup keys choose] := by
    apply tsub_le_iff_right.mpr
    have gap := fun x => wide_gap (p x) queries
      (program_cost nonce sp x.1 scope x.2.val steps q qOut x.2.property)
    refine (lintegral_mono gap).trans ?_
    rw [lintegral_add_left Measurable.of_discrete,lintegral_const]
    exact add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
  refine (mul_le_mul' le (tsub_le_tsub_right (ENNReal.div_le_div_right le _) _)).trans ?_
  exact OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete (setup keys choose)
    acc _ _ _ (fun _ => prEvent_le_one _)
    (fun x => live_bound nonce sp x.1 scope x.2.val steps q qOut x.2.property)

end
end P521.Spec.Security.MuSig.Live
