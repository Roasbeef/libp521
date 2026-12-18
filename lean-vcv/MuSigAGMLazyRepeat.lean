import MuSigAGMLazyLaw
import MuSigAGMLazyReplay
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
Reordering and reusing adaptive reads from the same lazy stream.
Both laws keep the final cache and allow the continuation to return
the joint observations.
-/

namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec
open SchnorrRoute (Raw)

variable {tail : Nat} {α β γ : Type}

/-- Every read in the second run hits the cache, even if the intervening
    program used the first result to choose which addresses to query. -/
theorem repeat_after (p : OracleComp (Bytes →ₒ Raw tail) α)
    (g : α → OracleComp (Bytes →ₒ Raw tail) γ)
    (f : α → γ → α → OracleComp (Bytes →ₒ Raw tail) β) (c : Cache tail) :
    (simulateQ (Bytes →ₒ Raw tail).randomOracle (do
      let x ← p
      let y ← g x
      let x' ← p
      f x y x')).run c =
    (simulateQ (Bytes →ₒ Raw tail).randomOracle (do
      let x ← p
      let y ← g x
      f x y x)).run c := by
  simp only [simulateQ_bind, StateT.run_bind]
  apply bind_congr_of_forall_mem_support
  intro z hz
  apply bind_congr_of_forall_mem_support
  intro w hw
  have reads := QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
    uniformSampleImpl p hz
  have grows := (replay (g z.1) z.2 hw).1
  have again : (simulateQ (Bytes →ₒ Raw tail).randomOracle p).run w.2 = pure (z.1,w.2) :=
    QueryImpl.run_simulateQ_withCaching_eq_pure_of_toPartialImpl uniformSampleImpl p
      (QueryCache.simulateQ_toPartialImpl_mono grows p reads)
  rw [again, pure_bind]

/-- A fixed observer can run before or after the prefetch. Both outputs
    remain available to the continuation, which may query the same stream. -/
theorem swap_before (p : OracleComp (Bytes →ₒ Raw tail) α)
    (g : OracleComp (Bytes →ₒ Raw tail) γ)
    (f : α → γ → OracleComp (Bytes →ₒ Raw tail) β) (c : Cache tail) :
    (simulateQ (Bytes →ₒ Raw tail).randomOracle (do
      let x ← p
      let y ← g
      f x y)).run c =ᵈ
    (simulateQ (Bytes →ₒ Raw tail).randomOracle (do
      let y ← g
      let x ← p
      f x y)).run c := by
  let : MeasurableSpace (β × Cache tail) := ⊤
  simp only [simulateQ_bind, StateT.run_bind]
  exact EvalDistEq.of_evalDist_eq
    (randomOracle.evalDist_simulateQ_run_bind_simulateQ_run_swap p g c
      (fun x y s => (simulateQ (Bytes →ₒ Raw tail).randomOracle (f x y)).run s))

end P521.Spec.Security.MuSig.AGM.Lazy
