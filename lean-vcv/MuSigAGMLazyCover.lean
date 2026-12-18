import MuSigAGMLazyReplay

/-!
Every adaptive program has finitely many possible next steps at each
query. We collect the addresses from every continuation, then combine
those lists for all members of a finite family. The list can be large
and need not give a practical bound on the number of queries.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec
open SchnorrRoute (Raw)
set_option exponentiation.threshold 2048

variable {tail : Nat} {α : Type} {ι : Type*} [Finite ι]

def Covers (xs : List Bytes) (p : OracleComp (Bytes →ₒ Raw tail) α) : Prop :=
  ∀ s t : Bytes → Raw tail, (∀ x ∈ xs, s x = t x) →
    simulateQ (fixed s) p = simulateQ (fixed t) p

private theorem combine (p : ι → OracleComp (Bytes →ₒ Raw tail) α)
    (covers : ∀ i, ∃ xs, Covers xs (p i)) : ∃ xs, ∀ i, Covers xs (p i) := by
  let := Fintype.ofFinite ι
  choose lists valid using covers
  refine ⟨Finset.univ.toList.flatMap lists,?_⟩
  intro i s t agree
  apply valid i s t
  intro x hx
  exact agree x (List.mem_flatMap.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ i),hx⟩)

theorem program_cover (p : OracleComp (Bytes →ₒ Raw tail) α) : ∃ xs, Covers xs p := by
  induction p using OracleComp.inductionOn with
  | pure a => exact ⟨[],fun _ _ _ => rfl⟩
  | query_bind x k ih =>
    obtain ⟨xs,valid⟩ := combine k ih
    refine ⟨x :: xs,?_⟩
    intro s t agree
    have first := agree x List.mem_cons_self
    simp only [simulateQ_bind,simulateQ_spec_query,fixed_query,pure_bind,first]
    exact valid (t x) s t fun y hy => agree y (List.mem_cons_of_mem x hy)

/-- One list works for every member of the family and every pair of
    streams that agree on it. The address type need not be finite. -/
theorem family_cover (p : ι → OracleComp (Bytes →ₒ Raw tail) α) :
    ∃ xs, ∀ i, Covers xs (p i) :=
  combine p fun i => program_cover (p i)

end P521.Spec.Security.MuSig.AGM.Lazy
