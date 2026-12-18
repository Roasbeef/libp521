import MuSigOMDL

/-!
After one share per pair, the remaining coordinates are the key and the
second log of each pair. A nonzero coefficient lets the solver omit one
coordinate and read all the others in q queries.
-/

namespace P521.Spec.Security.MuSig.AGM

open OMDL SchnorrCurve OracleComp OracleSpec
noncomputable section

variable {q : Nat}

def coords (x : Scalar) (uv : Fin q → Scalar × Scalar) : Option (Fin q) → Scalar
  | none => x
  | some i => (uv i).2

/-- If we omit the second log at i, use its query to read the key instead. -/
private def request (p : Option (Fin q)) (i : Fin q) : Linear q :=
  if p = some i then ⟨i,1,0,0⟩ else ⟨i,0,0,1⟩

private def readList (p : Option (Fin q)) : List (Fin q) → DLog q (Fin q → Scalar)
  | [] => pure (fun _ => 0)
  | i :: is => do
    let z ← OracleSpec.query (spec := Linear q →ₒ Scalar) (request p i)
    let zs ← readList p is
    return Function.update zs i z

private theorem readList_cost (p : Option (Fin q)) (is : List (Fin q)) :
    (readList p is).IsQueryBoundP (fun _ => True) is.length := by
  induction is with
  | nil => simp [readList]
  | cons i is ih => simp [readList,ih]

private theorem readList_correct (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p : Option (Fin q)) (is : List (Fin q)) (i : Fin q) (hi : i ∈ is) :
    (simulateQ (logs (x • generator) (publish ∘ uv)) (readList p is)).run i =
      if p = some i then x else (uv i).2 := by
  induction is with
  | nil => contradiction
  | cons h is ih =>
    rw [readList,simulateQ_bind,simulateQ_spec_query,Id.run_bind,simulateQ_bind,Id.run_bind,
      simulateQ_pure,Id.run_pure]
    by_cases eq : i = h
    · subst h
      rw [Function.update_self,logs_correct]
      by_cases hp : p = some i <;> simp [request,hp,Id.run]
    rw [Function.update_of_ne eq]
    exact ih ((List.mem_cons.mp hi).resolve_left eq)

def readOthers (p : Option (Fin q)) : DLog q (Option (Fin q) → Scalar) := do
  let zs ← readList p (List.finRange q)
  return fun
    | none => p.elim 0 zs
    | some i => zs i

theorem readOthers_cost (p : Option (Fin q)) :
    (readOthers p).IsQueryBoundP (fun _ => True) q := by
  simpa [readOthers] using readList_cost p (List.finRange q)

theorem readOthers_correct (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p j : Option (Fin q)) (ne : j ≠ p) :
    (simulateQ (logs (x • generator) (publish ∘ uv)) (readOthers p)).run j = coords x uv j := by
  rw [readOthers,simulateQ_bind,Id.run_bind,simulateQ_pure,Id.run_pure]
  cases j with
  | none =>
    cases p with
    | none => contradiction
    | some i => simpa [coords] using readList_correct x uv (some i) _ i (List.mem_finRange i)
  | some i => simpa [coords,Ne.symm ne] using readList_correct x uv p _ i (List.mem_finRange i)

end
end P521.Spec.Security.MuSig.AGM
