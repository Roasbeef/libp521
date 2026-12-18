import MuSigAGMStream

/-!
A discarded prefix of raw stream queries preserves the next client's
output law. The prefix and client share the same lazy oracle. Only the
client's output is observed, so the final cache may differ.
-/

namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp
open SchnorrRoute (Raw)

variable {tail : Nat} {α β : Type}

/-- Move an adaptive prefix after the client and discard its result.
    The client has no access to the prefix's return value. -/
theorem prefetch_program (a : OracleComp (Bytes →ₒ Raw tail) β)
    (p : OracleComp (Bytes →ₒ Raw tail) α) (c : (Bytes →ₒ Raw tail).QueryCache) :
    ((simulateQ (Bytes →ₒ Raw tail).randomOracle a).run c >>= fun z =>
      (simulateQ (Bytes →ₒ Raw tail).randomOracle p).run' z.2) =ᵈ
      (simulateQ (Bytes →ₒ Raw tail).randomOracle p).run' c := by
  let : MeasurableSpace α := ⊤
  have swap := randomOracle.evalDist_simulateQ_run_bind_simulateQ_run_swap a p c
    (fun _ output _ => pure output)
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def]
  refine (EvalDistEq.of_evalDist_eq swap).trans ?_
  exact EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _

/-- Prefetching one address also covers hits and repeated client queries. -/
theorem prefetch (x : Bytes) (p : OracleComp (Bytes →ₒ Raw tail) α)
    (c : (Bytes →ₒ Raw tail).QueryCache) :
    (((Bytes →ₒ Raw tail).randomOracle x).run c >>= fun z =>
      (simulateQ (Bytes →ₒ Raw tail).randomOracle p).run' z.2) =ᵈ
      (simulateQ (Bytes →ₒ Raw tail).randomOracle p).run' c := by
  simpa only [simulateQ_spec_query] using
    prefetch_program (liftM ((Bytes →ₒ Raw tail).query x)) p c

end P521.Spec.Security.MuSig.AGM.Lazy
