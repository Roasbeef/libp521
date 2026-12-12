import MasterExact

namespace P521.Spec.HD

-- The Go API returns one error per call. Dropping the failing
-- index from the draft walk leaves the same optional result.
theorem walk_result (sp : Profile) (parent : Node) (path : List Nat)
    (indices : ∀ i ∈ path, i < 2^32) :
    derivePath sp parent path = (Spec.walk (privateChild sp) parent path).toOption := by
  induction path generalizing parent with
  | nil => rfl
  | cons i rest ih =>
    have width := indices i (by simp)
    rw [derivePath,Spec.walk]
    simp only [privateChild,width,guard_true,pure_bind]
    by_cases zero : (child sp parent i).1 = 0
    · simp [guard,zero,Except.toOption]
    simp only [zero,ne_eq,not_false_eq_true,guard_true,pure_bind,ite_false]
    exact ih _ (fun j hj => indices j (by simp [hj]))

-- A failed constructor starts no walk. On success, each trace
-- uses the actual bytes returned by the preceding call.
theorem master_walk (sp : Profile) (seed : Bytes) (path : List Nat)
    (root out : Option Wire) (indices : ∀ i ∈ path, i < 2^32)
    (start : Triple.masterTrace sp seed root)
    (steps : match root with
      | none => out = none
      | some node => walk (privateStep sp) node path out) :
    out = ((master sp seed).bind fun node =>
      (Spec.walk (privateChild sp) node path).toOption).map (wire (be 66)) := by
  cases root with
  | none =>
    have eq := (master_exact _ _ _ start).1
    cases h : master sp seed with
    | none => exact steps
    | some node => simp [h] at eq
  | some node =>
    rw [master_path sp seed node path out start indices steps]
    simp only [walk_result _ _ _ indices]

end P521.Spec.HD

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HD.walk_result, ``P521.Spec.HD.master_walk] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
