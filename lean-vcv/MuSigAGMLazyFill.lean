import MuSigAGMLazyRepeat

/-!
A finite list of addresses suffices to sample a client's output whenever
its fixed-stream result depends only on those addresses. The list need
not be duplicate-free, and the client can still read other addresses.
-/

namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec
open SchnorrRoute (Raw)

variable {tail : Nat} {α : Type}

/-- Read each listed address into the shared cache. -/
def fill (tail : Nat) : List Bytes → OracleComp (Bytes →ₒ Raw tail) Unit
  | [] => pure ()
  | x :: xs => do
    let _ ← (Bytes →ₒ Raw tail).query x
    fill tail xs

theorem fill_caches (c : Cache tail) (xs : List Bytes) {v : Unit × Cache tail}
    (hit : v ∈ support ((simulateQ (Bytes →ₒ Raw tail).randomOracle (fill tail xs)).run c)) :
    ∀ x ∈ xs, ∃ y, v.2 x = some y := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih =>
    rw [fill, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hit
    obtain ⟨z, step, rest⟩ := hit
    intro t ht
    rcases List.mem_cons.mp ht with rfl | later
    · exact ⟨z.1, (replay (fill tail xs) z.2 rest).1
        (QueryImpl.withCaching_run_caches uniformSampleImpl _ _ _ step)⟩
    exact ih z.2 rest t later

/-- The initial cache can contain arbitrary answers. Once the prefix has
    run, any completion of its cache agrees with the client's final cache
    on all the addresses that determine the result. -/
theorem fill_law_from (c : Cache tail) (xs : List Bytes)
    (p : OracleComp (Bytes →ₒ Raw tail) α) (fallback : Bytes → Raw tail)
    (same : ∀ s t : Bytes → Raw tail, (∀ x ∈ xs, s x = t x) →
      simulateQ (fixed s) p = simulateQ (fixed t) p) :
    (simulateQ (Bytes →ₒ Raw tail).randomOracle p).run' c =ᵈ
      ((simulateQ (Bytes →ₒ Raw tail).randomOracle (fill tail xs)).run c >>= fun v =>
        simulateQ (fixed (complete v.2 fallback)) p) := by
  refine (prefetch_program (fill tail xs) p c).symm.trans ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun v hv => ?_
  rw [StateT.run'_eq, map_eq_bind_pure_comp]
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_const
    ((simulateQ (Bytes →ₒ Raw tail).randomOracle p).run v.2) _)
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun w hw => ?_
  obtain ⟨grows, result⟩ := replay p v.2 hw
  have agree : ∀ x ∈ xs, complete v.2 fallback x = complete w.2 fallback x := by
    intro x hx
    obtain ⟨y, hy⟩ := fill_caches c xs hv x hx
    exact (complete_agrees _ fallback x y hy).trans
      (complete_agrees _ fallback x y (grows hy)).symm
  rw [same _ _ agree, result _ (complete_agrees _ fallback)]
  exact EvalDistEq.rfl

theorem fill_law (xs : List Bytes) (p : OracleComp (Bytes →ₒ Raw tail) α)
    (fallback : Bytes → Raw tail)
    (same : ∀ s t : Bytes → Raw tail, (∀ x ∈ xs, s x = t x) →
      simulateQ (fixed s) p = simulateQ (fixed t) p) :
    (simulateQ (Bytes →ₒ Raw tail).randomOracle p).run' ∅ =ᵈ
      ((simulateQ (Bytes →ₒ Raw tail).randomOracle (fill tail xs)).run ∅ >>= fun v =>
        simulateQ (fixed (complete v.2 fallback)) p) :=
  fill_law_from ∅ xs p fallback same

end P521.Spec.Security.MuSig.AGM.Lazy
