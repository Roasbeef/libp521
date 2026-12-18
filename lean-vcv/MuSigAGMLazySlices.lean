import MuSigAGMFamily

/-!
A schedule can sample its initial cache before running the ideal game.
We compare only the distribution of the key, pair tape and completed
profile. Each uncovered event retains the original loss predicate so
that a first-use declaration is still required on that event.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp
open scoped ENNReal
noncomputable section
set_option exponentiation.threshold 2048

variable {q m l tail : Nat} {ι : Type} [Fintype ι]

def scheduled (sample : ProbComp (Shared.Schedule q m l tail)) :
    ProbComp (Shared.Schedule q m l tail × Shared.History q) := do
  let a ← sample
  let h ← Shared.ideal a
  return (a,h)

def viewed (z : Shared.Schedule q m l tail × Shared.History q) : Shared.View q :=
  Shared.view z.1 z.2

/-- The selector can depend on the entire view. The budget bound only
    needs to hold for schedules the sampler can actually produce. -/
theorem selection_bound (base : ProbComp (Shared.View q)) (peer : Profile → Single.Strategy q)
    (loss : Shared.View q → Prop) (guarded : ∀ v, loss v → Shared.loss peer v)
    (other : ι → ProbComp (Shared.Schedule q m l tail)) (pick : Shared.View q → ι)
    (cap : ι → ℝ≥0∞) (same : ∀ i, base =ᵈ (viewed <$> scheduled (other i)))
    (bounded : ∀ i a, a ∈ support (other i) → Shared.budget a ≤ cap i) :
    Pr{let v ← base}[loss v] ≤
      ∑ i, (Pr{let z ← scheduled (other i)}[
        pick (viewed z) = i ∧ loss (viewed z) ∧ ¬ Shared.covered z.1 peer z.2] + cap i) := by
  let slice := fun i (v : Shared.View q) => pick v = i ∧ loss v
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
    (f := fun i => Pr{let v ← base}[slice i v]) ?_)
  · refine le_trans ?_ (prEvent_exists_le base slice)
    exact prEvent_mono _ _ _ fun v bad => ⟨pick v,rfl,bad⟩
  intro i _
  rw [(same i).prEvent_eq (slice i),prEvent_map]
  refine le_trans (prEvent_le_prEvent_add_prEvent_of_imp _
    (r := fun z => Shared.covered z.1 peer z.2 ∧ ¬ Shared.rank z.1 peer z.2) ?_)
    (add_le_add le_rfl ?_)
  · rintro z ⟨chosen,bad⟩ outside
    exact ⟨chosen,bad,fun valid => outside ⟨valid,(guarded (viewed z) bad).2⟩⟩
  unfold scheduled
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun a mem => ?_
  rw [← map_eq_pure_bind,prEvent_map]
  exact (Shared.inside_bound a peer).trans (bounded i a mem)

end
end P521.Spec.Security.MuSig.AGM.Lazy
