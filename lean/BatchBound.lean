import BatchSingle

namespace P521.Spec.Batch

-- Index only the sampled coefficients. The first equation has
-- coefficient one and contributes its residual directly.
abbrev Draw := Fin (n-1)

def cancels {k : Nat} (first : curve.Point) (errors : Fin k → curve.Point)
    (weights : Fin k → Draw) :=
  first + ∑ i, (weights i).val.succ • errors i = 0

private theorem restore {k : Nat} (first : curve.Point) (errors : Fin k → curve.Point)
    (i : Fin k) (bad : errors i ≠ 0) (a b : Fin k → Draw)
    (ha : cancels first errors a) (hb : cancels first errors b)
    (same : ∀ j, j ≠ i → a j = b j) : a = b := by
  let rest := fun w : Fin k → Draw =>
    (∑ j ∈ Finset.univ.erase i, (w j).val.succ • errors j) + first
  have fixed : rest a = rest b := by
    unfold rest
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [same j (Finset.mem_erase.mp hj).1]
  have split (w : Fin k → Draw) (h : cancels first errors w) :
      (w i).val.succ • errors i + rest w = 0 := by
    unfold rest
    rw [← add_assoc,Finset.add_sum_erase _ (fun j => (w j).val.succ • errors j) (Finset.mem_univ i),add_comm]
    exact h
  have limit (w : Draw) : w.val.succ < n := by
    have := w.isLt
    omega
  funext j
  by_cases eq : j = i
  · subst j
    apply Fin.ext
    apply Nat.succ.inj
    exact unique_weight _ _ bad (limit _) (limit _) (split a ha) (fixed.symm ▸ split b hb)
  exact same j eq

-- Overwrite one sampled weight with any other legal value. An
-- accepting assignment can be recovered because all other weights
-- determine the overwritten one uniquely.
theorem cancellation_bound {k : Nat} (first : curve.Point) (errors : Fin k → curve.Point)
    (invalid : first ≠ 0 ∨ ∃ i, errors i ≠ 0) :
    Nat.card {w : Fin k → Draw // cancels first errors w} * (n-1) ≤
      Nat.card (Fin k → Draw) := by
  classical
  by_cases later : ∃ i, errors i ≠ 0
  · obtain ⟨i,bad⟩ := later
    let A := {w : Fin k → Draw // cancels first errors w}
    let put := fun p : A × Draw => Function.update p.1.val i p.2
    have inj : Function.Injective put := by
      rintro ⟨a,x⟩ ⟨b,y⟩ eq
      change Function.update a.val i x = Function.update b.val i y at eq
      apply Prod.ext
      · apply Subtype.ext
        apply restore first errors i bad _ _ a.property b.property
        intro j ne
        simpa only [Function.update_of_ne ne] using congrFun eq j
      · simpa only [Function.update_self] using congrFun eq i
    have count := Nat.card_le_card_of_injective put inj
    rw [Nat.card_prod,Nat.card_fin] at count
    exact count
  have bad := invalid.resolve_right later
  push Not at later
  have empty : IsEmpty {w : Fin k → Draw // cancels first errors w} := by
    refine ⟨fun w => bad ?_⟩
    simpa [cancels,later] using w.property
  simp

-- Reindex the actual weighted sum by the positions of the draws.
theorem cancels_iff (head : Item) (tail : List Item) (w : Fin tail.length → Draw)
    (unit : head.weight = 1) (order : ∀ i, (tail.get i).weight = (w i).val.succ) :
    cancels (residual head) (fun i => residual (tail.get i)) w ↔
      ((head :: tail).map fun row => row.weight • residual row).sum = 0 := by
  rw [cancels,List.map_cons,List.sum_cons,unit,one_smul]
  have eq : tail.map (fun row => row.weight • residual row) =
      List.ofFn (fun i => (w i).val.succ • residual (tail.get i)) := by
    conv => lhs; arg 2; rw [← List.ofFn_get tail]
    rw [List.map_ofFn]
    congr 1
    funext i
    exact congrArg (fun k : Nat => k • residual (tail.get i)) (order i)
  rw [eq,List.sum_ofFn]

theorem failed_row (items : List WireItem) (rows : List WeightedRow)
    (inputs : List.Forall₂ (inputRow shake) items rows)
    (bad : ∃ item ∈ items, passes item = false) :
    ∃ row ∈ rows.map interpret, residual row ≠ 0 := by
  obtain ⟨item,mem,fail⟩ := bad
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  have hj : i < rows.length := inputs.length_eq ▸ hi
  obtain ⟨r,s,bytes,w,hr,hs,eq⟩ := (List.forall₂_iff_get.mp inputs).2 i hi hj
  refine ⟨interpret rows[i],List.mem_map_of_mem (List.getElem_mem hj),?_⟩
  intro zero
  simp only [List.get_eq_getElem] at bytes w eq
  have pass : passes items[i] = true := by
    rw [passes,bytes,verify_iff _ _ _ _ _ w hr hs,
      (prepared_valid shake _ _ _ _ hr rows[i].1 rows[i].2 eq).2]
    exact sub_eq_zero.mp zero
  simp [pass] at fail

-- Count coefficient assignments for the fixed rows from the actual
-- check. No probability distribution on the caller's reader is assumed.
theorem ordered_bound {α : Type} (scalar : α → Nat) (point : α → Triple)
    (ts : List α) (ok : Bool) (items : List WireItem) (draws : List Bytes)
    (head : WeightedRow) (tail : List WeightedRow) (weights : List Nat)
    (trace : orderedDraws items draws (head :: tail) weights)
    (check : weightedCheck scalar point ts (head :: tail) ok)
    (bad : ∃ item ∈ items, passes item = false) :
    let first := residual (interpret head)
    let rows := tail.map interpret
    let errors := fun i => residual (rows.get i)
    (∃ w : Fin rows.length → Draw,
      (∀ i, (rows.get i).weight = (w i).val.succ) ∧
      (ok = true ↔ cancels first errors w)) ∧
    Nat.card {w : Fin rows.length → Draw // cancels first errors w} * (n-1) ≤
      Nat.card (Fin rows.length → Draw) := by
  intro first rows errors
  obtain ⟨inputs,ready,bounds⟩ := ordered_facts _ _ _ _ trace
  constructor
  · have legal (i : Fin rows.length) :
        0 < (rows.get i).weight ∧ (rows.get i).weight < n := by
      obtain ⟨row,mem,eq⟩ := List.mem_map.mp (show rows.get i ∈ tail.map interpret from
        List.get_mem rows i)
      rw [← eq]
      exact bounds row (List.mem_cons_of_mem _ mem)
    let w : Fin rows.length → Draw := fun i =>
      ⟨(rows.get i).weight - 1,by have := legal i; omega⟩
    have order (i) : (rows.get i).weight = (w i).val.succ := by
      exact (Nat.succ_pred_eq_of_pos (legal i).1).symm
    have unit : (interpret head).weight = 1 :=
      (List.cons.inj trace.2.2.2.2.1).1.symm
    refine ⟨w,order,?_⟩
    rw [weighted_exact scalar point ts _ _ ready check]
    exact (cancels_iff _ rows w unit order).symm
  apply cancellation_bound
  obtain ⟨row,mem,nz⟩ := failed_row items _ inputs bad
  rcases List.mem_cons.mp mem with rfl | later
  · exact Or.inl nz
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp later
  exact Or.inr ⟨i,by unfold errors; rw [eq]; exact nz⟩

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.cancellation_bound, ``P521.Spec.Batch.cancels_iff,
      ``P521.Spec.Batch.failed_row, ``P521.Spec.Batch.ordered_bound] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
