import MuSigAGMLazyBase

/-!
The final cache records every answer on the path taken by an adaptive
program. Any completion of that cache reproduces the result. This is
a statement about support, with no distribution on the unused addresses.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec
open SchnorrRoute (Raw)
noncomputable section
set_option exponentiation.threshold 2048

variable {tail : Nat} {α : Type}

abbrev Cache (tail : Nat) := (Bytes →ₒ Raw tail).QueryCache

def Agrees (c : Cache tail) (stream : Bytes → Raw tail) : Prop :=
  ∀ x y, c x = some y → stream x = y

def complete (c : Cache tail) (fallback : Bytes → Raw tail) (x : Bytes) : Raw tail :=
  (c x).getD (fallback x)

theorem complete_agrees (c : Cache tail) (fallback : Bytes → Raw tail) :
    Agrees c (complete c fallback) := by
  intro x y hit
  simp only [complete,hit,Option.getD_some]

theorem exists_completion (c : Cache tail) : ∃ stream, Agrees c stream :=
  ⟨_,complete_agrees c (fun _ => default)⟩

/-- Even when the next address depends on the previous answer, every
    completion of the final cache gives that same answer. -/
theorem replay (p : OracleComp (Bytes →ₒ Raw tail) α) (initial : Cache tail)
    {result : α} {finalCache : Cache tail}
    (reach : (result,finalCache) ∈ support
      ((simulateQ (Bytes →ₒ Raw tail).randomOracle p).run initial)) :
    initial ≤ finalCache ∧ ∀ stream, Agrees finalCache stream →
      simulateQ (fixed stream) p = pure result := by
  induction p using OracleComp.inductionOn generalizing initial with
  | pure x =>
    rw [simulateQ_pure,StateT.run_pure] at reach
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_mem_support_pure _ reach)
    exact ⟨le_rfl,fun _ _ => rfl⟩
  | query_bind x k ih =>
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at reach
    obtain ⟨⟨y,mid⟩,step,rest⟩ := reach
    obtain ⟨later,same⟩ := ih y mid rest
    have first : initial ≤ mid := QueryImpl.withCaching_cache_le uniformSampleImpl x initial _ step
    have hit : mid x = some y := QueryImpl.withCaching_run_caches uniformSampleImpl x initial _ step
    refine ⟨first.trans later,?_⟩
    intro stream agree
    rw [simulateQ_bind,simulateQ_spec_query,fixed_query,agree x y (later hit),pure_bind]
    exact same stream agree

end
end P521.Spec.Security.MuSig.AGM.Lazy
