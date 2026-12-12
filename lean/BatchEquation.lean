import BucketBridge

namespace P521.Spec.Batch

set_option exponentiation.threshold 2048

-- Go accumulates reduced products, reducing again after each addition.
-- The group equation uses a single reduction of the full sum.
theorem weighted_sum (rows : List Item) (start : Nat) (small : start < n) :
    rows.foldl (fun a row => (a + left row % n) % n) start =
      (start + (rows.map left).sum) % n := by
  induction rows generalizing start with
  | nil => simp [Nat.mod_eq_of_lt small]
  | cons row rows ih =>
    rw [List.foldl_cons,ih _ (Nat.mod_lt _ prime_n.pos),List.map_cons,List.sum_cons,
      Nat.add_mod_mod,Nat.mod_add_mod,add_assoc]

-- The term list contains the nonce first and the key second for each row.
-- Equality here is the projective cross-product test used by CheckBatchNonConst.
theorem weighted_equation {α : Type} (scalar : α → Nat) (point : α → Triple)
    (value : α → curve.Point) (xs : List α) (rows : List Item)
    (ok : ∀ x ∈ xs, represents (point x).coords (value x))
    (order : xs.map (fun x => (scalar x,value x)) = terms rows)
    (weights : ∀ r ∈ rows, r.weight < n) :
    let k := rows.foldl (fun a row => (a + left row % n) % n) 0
    let a := Triple.accumulate k 105
    let b := scan scalar point xs 131
    (Triple.mul a.x b.z = Triple.mul b.x a.z ∧ Triple.mul a.y b.z = Triple.mul b.y a.z) ↔
      (rows.map fun row => row.weight • residual row).sum = 0 := by
  intro k a b
  have total : k = (rows.map left).sum % n := by
    unfold k
    rw [weighted_sum _ _ prime_n.pos,zero_add]
  have lhs : represents a.coords (((rows.map left).sum % n) • generator) := by
    unfold a
    rw [total]
    exact Triple.mulBase_correct _ (lt_trans (Nat.mod_lt _ prime_n.pos) (by decide))
  have rhs : represents b.coords (rows.map right).sum := by
    have rep := scan_prefix scalar point value xs ok 131 (by decide)
    have layout : shifted scalar value xs (131-131) = terms rows := by
      simpa [shifted] using order
    rw [layout,batch_rhs _ weights] at rep
    exact rep
  rw [Triple.equal_correct a b lhs rhs,← aggregate,sub_eq_zero]

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  let deps ← liftCoreM (collectAxioms ``P521.Spec.Batch.weighted_equation)
  let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "Unexpected weighted equation axioms {extra}"
