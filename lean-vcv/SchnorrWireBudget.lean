import SchnorrAdapterBudget
import SchnorrFrontendSplice
import SchnorrLogCoverage

/-! A signing request reads the auxiliary mask, nonce and challenge.
Only the nonce changes distribution. We conservatively count both nonce and challenge reads. The verifier adds at
most one challenge read, and the logs travel with the result. -/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrRoute SchnorrCurve Security TwoRoleOracle
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

private theorem lift_step_budget (countAux : Bool) (id : String)
    (pk : PackedPoint) (d : Scalar) {tail : Nat}
    (q : (Wire tail).Domain) (s : State tail) :
    (simulateQ (compilePrefix id pk tail) ((handleLogged id tail d pk q).run s)).IsQueryBoundP
      (fun t => chargeRaw (tail := tail) (fun x => countAux || reweightCell id pk x) t = true)
      ((if charge false q then 1 else 0) + (if charge true q then (if countAux then 3 else 2) else 0)) := by
  rcases q with ((i | ⟨x,w⟩) | ask)
  · simp [handleLogged,handleBody,compilePrefix,charge,chargeRaw]
  · cases countAux <;> simp [handleLogged,handleBody,StateT.run,compilePrefix,charge,chargeRaw]
  · cases countAux <;> simp [handleLogged,signLogged,StateT.run,askCell,askPrivate,
      compilePrefix,charge,chargeRaw,reweightCell,routeHashOnly,route_encode]

private theorem lift_run_budget (countAux : Bool) (id : String)
    (pk : PackedPoint) (d : Scalar) {tail : Nat}
    {α : Type} (p : OracleComp (Wire tail) α) (s : State tail) (qS qH : ℕ)
    (hS : p.IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : p.IsQueryBoundP (fun t => charge false t = true) qH) :
    (simulateQ (compilePrefix id pk tail) ((simulateQ (handleLogged id tail d pk) p).run s))
      |>.IsQueryBoundP
        (fun t => chargeRaw (tail := tail) (fun x => countAux || reweightCell id pk x) t = true)
        (qH + (if countAux then 3 else 2)*qS) := by
  induction p using OracleComp.inductionOn generalizing s qS qH with
  | pure a => simp
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hS hH
    rw [simulateQ_query_bind,StateT.run_bind,simulateQ_bind]
    refine isQueryBoundP_bind_le (lift_step_budget countAux id pk d q s)
      (fun z _ => ih z.1 z.2 _ _ (hS.2 z.1) (hH.2 z.1)) ?_
    have hs := hS.1
    have hh := hH.1
    cases countAux <;> rcases q with ((i | x) | t) <;> simp [charge] at hs hh ⊢ <;> omega

private theorem byteGame_cost (countAux : Bool) (id : String)
    (pk : PackedPoint) (tail : Nat) (d : Scalar)
    (a : WireAdversary tail) (qS qH : ℕ)
    (hS : (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    (byteGame id pk tail d a).IsQueryBoundP
      (fun t => chargeRaw (tail := tail) (fun x => countAux || reweightCell id pk x) t = true)
      (qH + (if countAux then 3 else 2)*qS + 1) := by
  unfold byteGame frontendGame
  rw [simulateQ_bind]
  refine isQueryBoundP_bind (lift_run_budget countAux id pk d _ _ qS qH hS hH) ?_
  rintro ⟨⟨m,sig⟩,s⟩ _
  simp only [simulateQ_bind,simulateQ_pure]
  refine isQueryBoundP_bind_le (n := 1) (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _) le_rfl
  unfold verifyBody
  split
  · cases countAux <;> simp [askCell,compilePrefix,chargeRaw]
  · simp

/-- Count every prefix read, including auxiliary masks and cache hits.
    The adversary's local random choices are outside this budget. -/
theorem byteGame_read_budget (id : String) (pk : PackedPoint) (tail : Nat) (d : Scalar)
    (a : WireAdversary tail) (qS qH : ℕ)
    (hS : (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    (byteGame id pk tail d a).IsQueryBoundP
      (fun t => chargeRaw (tail := tail) (fun _ : Bool × Bytes => true) t = true) (qH + 3*qS + 1) := by
  simpa using byteGame_cost true id pk tail d a qS qH hS hH

theorem byteGame_lift_budget (id : String) (pk : PackedPoint) (tail : Nat) (d : Scalar)
    (a : WireAdversary tail) (qS qH : ℕ)
    (hS : (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    (byteGame id pk tail d a).IsQueryBoundP
      (fun t => chargeRaw (tail := tail) (reweightCell id pk) t = true) (qH + 2*qS + 1) := by
  simpa using byteGame_cost false id pk tail d a qS qH hS hH

theorem byteGame_lift_tv (id : String) (pk : PackedPoint) (tail : Nat) (d : Scalar)
    (a : WireAdversary tail) (qS qH : ℕ)
    (hS : (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    letI : MeasurableSpace ((Bool × DynamicLog) × SplitCache tail) := ⊤
    measureETVDist
      ((simulateQ (Roles Bytes (Raw tail)).romImpl (byteGame id pk tail d a)).run ∅)
      ((simulateQ (reweighted id pk tail) (byteGame id pk tail d a)).run ∅) ≤
        ↑(qH + 2*qS + 1) * drawEpsilon :=
  liftRaw_run tail (reweightCell id pk) _ (byteGame_lift_budget id pk tail d a qS qH hS hH) (fun t => !t.1)

/-- Reduce the shared byte experiment to the memoized signer. Charging
the union once avoids paying for the reweighting twice. -/
theorem byteGame_le_memo (id : String) (pk : PackedPoint) (tail : Nat) (d : Scalar)
    (hd : d ≠ 0) (key : SchnorrCurve.encode (d • generator) = some pk)
    (a : WireAdversary tail) (qS qH : ℕ)
    (hS : (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    Pr{let z ← (simulateQ rawBare (byteGame id pk tail d a)).run ∅}[z.1.1 = true] ≤
      Pr{let z ← (simulateQ (mixedTarget id pk d) (memoGame id pk tail a)).run' ⟨Shadow.empty tail,∅⟩}[z.1 = true ∨
          (maskWitness id (d • generator) z.2.masks z.2.probes).isSome = true] +
      ↑(qH + 2*qS + 1) * drawEpsilon := by
  let p := byteGame id pk tail d a
  let win (z : Bool × DynamicLog) := z.1 = true ∨
    (maskWitness id (d • generator) z.2.masks z.2.probes).isSome = true
  let : MeasurableSpace ((Bool × DynamicLog) × SplitCache tail) := ⊤
  have exactRun := (byteGame_reweighted_memo id pk tail d hd key a).prEvent_eq win
  rw [StateT.run'_eq,prEvent_map] at exactRun
  have splitRun := (split_flatten p Tables.empty).prEvent_eq (fun z => win z.1)
  have empty : flatten (tail := tail) Tables.empty = ∅ := by
    apply QueryCache.ext
    rintro ⟨_ | _,x⟩ <;> rfl
  rw [prEvent_map,empty] at splitRun
  refine (byte_forgery_or_witness id d hd pk tail a).trans ?_
  refine le_of_eq_of_le splitRun.symm ?_
  refine (prEvent_le_prEvent_add_measureETVDist _
    ((simulateQ (reweighted id pk tail) p).run ∅) (fun z => win z.1)
    Measurable.of_discrete).trans ?_
  exact add_le_add exactRun.le (byteGame_lift_tv id pk tail d a qS qH hS hH)

end
end P521.Spec.SchnorrAdapter
