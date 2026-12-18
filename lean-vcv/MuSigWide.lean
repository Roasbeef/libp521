import MuSigProfile
import VCVio.EvalDist.Inequalities
import VCVio.OracleComp.Coercions.SubSpec.Measure

/-!
The live signer, player and verifier see only challenge answers here.
The uniform 32-byte draw and the managed challenge have the same law.
No reduction distance enters the replay bound.
-/
namespace P521.Spec.Security.MuSig.Live

open OracleComp OracleSpec SchnorrCurve FiatShamir AggregateFork
open scoped ENNReal
open MeasureTheory
open SchnorrCurve.Short256 (E)
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

local instance : UniformAnswerMeasure (Unit →ₒ E) :=
  UniformAnswerMeasure.ofFiniteNonempty _
local instance : MeasurableSpace E := ⊤
local instance : MeasurableSingletonClass E := ⟨fun _ => trivial⟩

abbrev Table := Fork.SimState Bytes Commitment E
abbrev Coins := OracleComp (Fork.wrappedSpec E)

def wideDraw : Coins E :=
  liftComp ($ᵗ E) (Fork.wrappedSpec E)

theorem wide_distance :
    measureETVDist wideDraw (Fork.wrappedChallengeQuery E) = 0 := by
  unfold measureETVDist wideDraw Fork.wrappedChallengeQuery
  rw [evalDist_liftComp_uniform,evalDist_liftM_query_uniform (spec := Fork.wrappedSpec E) (.inr ())]
  simp [SampleableType.evalDist_uniformSample]

/-- Keep both the cache and the order of first reads. Only a miss
    changes how the scalar is sampled. -/
def wideOracle : QueryImpl (Bytes × Commitment →ₒ E) (StateT Table Coins) :=
  ⟨fun t st => match st.1 t with
    | some e => pure (e,st)
    | none => (fun e => (e,st.1.cacheQuery t e,st.2 ++ [t])) <$> wideDraw⟩

abbrev wideHandler := Fork.unifForward Bytes Commitment E + wideOracle

private theorem wide_step (t : Bytes × Commitment) (st : Table) :
    letI : MeasurableSpace (E × Table) := ⊤
    measureETVDist ((wideOracle t).run st)
      ((Fork.roImpl Bytes Commitment E t).run st) ≤ 0 := by
  let : MeasurableSpace (E × Table) := ⊤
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
      Pr{let x ← main (wrap p)}[x.verified = true] := by
  have cost : nmaHashQueryBound Bytes (p >>= check) (q+1) := by
    apply nmaHashQueryBound_bind Bytes budget
    rintro (_ | c) <;> simp [check,nmaHashQueryBound]
  let : MeasurableSpace (Bool × Table) := ⊤
  have tv : measureETVDist ((simulateQ wideHandler (p >>= check)).run (∅,[]))
      ((simulateQ handler (p >>= check)).run (∅,[])) ≤ ↑(q+1) * 0 := by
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
  simp only [mul_zero] at tv
  simpa only [add_zero] using (prEvent_le_prEvent_add_measureETVDist _ _ (fun z => z.1 = true)
    Measurable.of_discrete).trans (add_le_add le_rfl tv)


/-- Transfer the success probability of the live draw experiment
    to the fork. The historical theorem name is retained for the audit. -/
theorem wide_live_bound (nonce : NonceAlgorithm) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Player sp) (steps q qOut : Nat) (budget : a.bounded q qOut) :
    let p := program nonce sp d scope a steps
    let queries := steps*(q+1)+qOut
    let ε := Pr{let b ← wideGame p}[b = true]
    ε * (ε / (queries + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤
      Pr{let result ← replay (wrap p) queries}[success result ∧
        ∃ x y, result = some (x,y) ∧ recorded nonce sp d scope a steps x ∧
          recorded nonce sp d scope a steps y] := by
  intro p queries ε
  have le : ε ≤ Pr{let x ← main (wrap p)}[x.verified = true] :=
    wide_gap p queries (program_cost _ _ _ _ _ _ _ _ budget)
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
    let ε := (∫⁻ x, Pr{let b ← wideGame (p x)}[b = true] ∂𝒟[setup keys choose])
    ε * (ε / (queries + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤
      ∫⁻ x, Pr{let result ← replay (wrap (p x)) queries}[success result ∧
        ∃ u v, result = some (u,v) ∧ recorded nonce sp x.1 scope x.2.val steps u ∧
          recorded nonce sp x.1 scope x.2.val steps v] ∂𝒟[setup keys choose] := by
  let : MeasurableSpace (Forgery.Key × Bounded sp q qOut) := ⊤
  intro queries p ε
  let acc := fun x => Pr{let t ← main (wrap (p x))}[t.verified = true]
  have le : ε ≤ ∫⁻ x, acc x ∂𝒟[setup keys choose] := by
    exact lintegral_mono (fun x => wide_gap (p x) queries
      (program_cost nonce sp x.1 scope x.2.val steps q qOut x.2.property))
  refine (mul_le_mul' le (tsub_le_tsub_right (ENNReal.div_le_div_right le _) _)).trans ?_
  exact OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete (setup keys choose)
    acc _ _ _ (fun _ => prEvent_le_one _)
    (fun x => live_bound nonce sp x.1 scope x.2.val steps q qOut x.2.property)

end
end P521.Spec.Security.MuSig.Live
