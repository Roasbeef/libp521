import MuSigAGMLazyCouple

/-!
A single stream distribution suffices for both the verdict and a
separate observation of the trial. The observer can return the whole
transcript, including the data needed to check a declaration.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec
open SchnorrRoute (Raw)
noncomputable section
set_option exponentiation.threshold 2048

variable {tail q r : Nat} {α : Type}

def observe (p : Forgery.Key → (Fin q → Seed) → OracleComp (Bytes →ₒ Raw tail) α) :
    ProbComp α := do
  let d ← Single.keyDraw
  let seeds ← NonceTape.seedDraw q
  (simulateQ (Bytes →ₒ Raw tail).randomOracle (p d seeds)).run' ∅

theorem observe_overlay (id : String)
    (p : Forgery.Key → (Fin q → Seed) → OracleComp (Bytes →ₒ Raw tail) α)
    (f : Transfer.Input tail q → α)
    (agree : ∀ d seeds s, simulateQ (fixed s) (p d seeds) = pure (f ⟨d,id,s,seeds⟩))
    {xs : List Bytes} (ok : ∀ d seeds, Covers xs (p d seeds)) :
    observe p =ᵈ f <$> inputs id (streams tail xs) q := by
  simp only [observe,inputs,overlay,map_bind,map_pure]
  apply EvalDistEq.bind_right
  intro d
  apply EvalDistEq.bind_right
  intro seeds
  refine (prefetch_program (prefetchTape tail id d seeds) _ ∅).symm.trans ?_
  apply EvalDistEq.bind_right
  intro v
  refine (cached_law _ v.2 (ok d seeds)).trans ?_
  apply EvalDistEq.bind_right
  intro s
  rw [agree]

theorem online_overlay (b : Probes.Player q r) (id : String) {xs : List Bytes}
    (ok : Enough b id tail xs) :
    online b id tail =ᵈ verdict b <$> inputs id (streams tail xs) q :=
  observe_overlay id _ _ (trial_fixed b id) ok

theorem common_cover (b : Probes.Player q r) (id : String)
    (p : Forgery.Key → (Fin q → Seed) → OracleComp (Bytes →ₒ Raw tail) α) :
    ∃ xs, Enough b id tail xs ∧ ∀ d seeds, Covers xs (p d seeds) := by
  obtain ⟨xs,trial⟩ := exists_enough b id tail
  obtain ⟨ys,obs⟩ := family_cover (fun x : Forgery.Key × (Fin q → Seed) => p x.1 x.2)
  refine ⟨xs ++ ys,?_,?_⟩
  · intro d seeds s t agree
    exact trial d seeds s t fun x hx => agree x (List.mem_append_left ys hx)
  · intro d seeds s t agree
    exact obs (d,seeds) s t fun x hx => agree x (List.mem_append_right xs hx)

end
end P521.Spec.Security.MuSig.AGM.Lazy
