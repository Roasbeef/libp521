import MuSigAGMLazyReplay

/-!
A cache populated before the client runs can stay separate from the
oracle's new entries. The client sees the same answers if each read
first checks the old cache and asks a fresh oracle only on a miss.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec
open SchnorrRoute (Raw)
noncomputable section
set_option exponentiation.threshold 2048

variable {tail : Nat} {α : Type}

def override (c : Cache tail) :
    QueryImpl (Bytes →ₒ Raw tail) (OracleComp (Bytes →ₒ Raw tail)) where
  toFun x := match c x with
    | some y => pure y
    | none => liftM ((Bytes →ₒ Raw tail).query x)

theorem override_fixed (stream : Bytes → Raw tail) (p : OracleComp (Bytes →ₒ Raw tail) α)
    (c : Cache tail) :
    simulateQ (fixed stream) (simulateQ (override c) p) =
      simulateQ (fixed (complete c stream)) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind x k ih =>
    rw [simulateQ_bind,simulateQ_spec_query,simulateQ_bind,simulateQ_bind,simulateQ_spec_query]
    cases h : c x <;> simp [override,complete,h] <;> exact ih _

/-- The left cache has the old answers and the new answers. On the
    right, the handler checks the old answers before consulting e. -/
private theorem run_override_from (p : OracleComp (Bytes →ₒ Raw tail) α)
    (c d e : Cache tail) (same : ∀ x, d x = (c x).or (e x)) :
    (simulateQ (Bytes →ₒ Raw tail).randomOracle p).run' d =
      (simulateQ (Bytes →ₒ Raw tail).randomOracle (simulateQ (override c) p)).run' e := by
  induction p using OracleComp.inductionOn generalizing d e with
  | pure a => simp [StateT.run'_eq]
  | query_bind x k ih =>
    simp only [StateT.run'_eq,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,
      randomOracle.run_eq,same x,override]
    cases old : c x with
    | some y =>
      simp only [Option.some_or,simulateQ_pure,StateT.run_pure,pure_bind]
      exact ih y d e same
    | none =>
      simp only [Option.none_or,simulateQ_spec_query,randomOracle.run_eq]
      cases e x with
      | some y =>
        simp only [pure_bind]
        exact ih y d e same
      | none =>
        simp only [bind_assoc,pure_bind,map_bind]
        apply bind_congr
        intro y
        apply ih y
        intro z
        by_cases eq : z = x
        · subst z
          simp [old,QueryCache.cacheQuery_self]
        rw [QueryCache.cacheQuery_of_ne _ _ eq,QueryCache.cacheQuery_of_ne _ _ eq,same]

theorem run_override (p : OracleComp (Bytes →ₒ Raw tail) α) (c : Cache tail) :
    (simulateQ (Bytes →ₒ Raw tail).randomOracle p).run' c =
      (simulateQ (Bytes →ₒ Raw tail).randomOracle (simulateQ (override c) p)).run' ∅ := by
  apply run_override_from
  intro x
  rw [QueryCache.empty_apply,Option.or_none]

end
end P521.Spec.Security.MuSig.AGM.Lazy
