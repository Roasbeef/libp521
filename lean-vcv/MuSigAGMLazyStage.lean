import MuSigAGMLazySecurity
import MuSigAGMLazySlices

/-!
Only the rank term needs a choice of roster and challenge cuts.
The independent ideal view contains the key, nonce tape and profile.
A proposed family of cuts must reproduce that distribution. This
condition is separate from the online oracle comparison.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp
open scoped ENNReal
noncomputable section
set_option exponentiation.threshold 2048

variable {q r tail m l : Nat} {ι : Type} [Fintype ι]
    (b : Probes.Player q r) (id : String) (declare : FirstUse.Declare q)

/-- Each slice pays for the rank estimate and for the declared,
    dependent wins that its chosen schedule fails to cover. -/
theorem staged_bound {xs : List Bytes} (ok : Enough b id tail xs)
    (other : ι → ProbComp (Shared.Schedule q m l tail)) (pick : Shared.View q → ι)
    (cap : ι → ℝ≥0∞)
    (same : ∀ i, ideal id (streams tail xs) q =ᵈ (viewed <$> scheduled (other i)))
    (bounded : ∀ i a, a ∈ support (other i) → Shared.budget a ≤ cap i) :
    let src := streams tail xs
    Pr{let win ← online b id tail}[win = true] ≤
      solved b id src +
      (∑ i, (Pr{let z ← scheduled (other i)}[
        pick (viewed z) = i ∧ loss b declare (viewed z) ∧
          ¬ Shared.covered z.1 (Probes.strategy b) z.2] + cap i)) +
      ↑(2*q) * drawEpsilon + (collision q + probeCost q r) +
        missing b id src declare := by
  intro src
  have guarded : ∀ v, loss b declare v → Shared.loss (Probes.strategy b) v :=
    fun _ h => ⟨h.1.win,h.2⟩
  have h := selection_bound _ _ _ guarded other pick cap same bounded
  exact (online_bound b id ok declare).trans (add_le_add
    (add_le_add (add_le_add (add_le_add le_rfl h) le_rfl) le_rfl) le_rfl)

end
end P521.Spec.Security.MuSig.AGM.Lazy
