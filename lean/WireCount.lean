import DraftCount
import BatchOutcomeExact
import BatchSingle

namespace P521.Spec.Batch

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000

-- A successful wire parse supplies the widths needed by draft_prepare.
private theorem row_exists (pk m sig : Bytes) (ok : equation shake pk m sig ≠ none) :
    ∃ row, inputRow shake (pk,m,sig) row := by
  have size : sig.size = 132 := by
    by_contra h
    simp [equation,guard,h] at ok
  have width : pk.size = 66 := by
    cases eq : unpack pk with
    | none => simp [equation,size,eq] at ok
    | some key => rw [← (unpack_sound pk key eq).1]; simp [pack,be]
  let r := sig.extract 0 66
  let s := sig.extract 66 132
  have hr : r.size = 66 := by simp [r,size]
  have hs : s.size = 66 := by simp [s,size]
  have bytes : sig = r ++ s := by
    unfold r s
    rw [Array.extract_append_extract]
    change sig = sig.extract 0 132
    rw [← size,Array.extract_size]
  rw [bytes,draft_prepare shake pk m r s width hr hs] at ok
  cases eq : prepare shake pk m r s with
  | none => simp [eq] at ok
  | some row => exact ⟨(row,1),r,s,bytes,width,hr,hs,eq⟩

private theorem rows_exist (items : List WireItem)
    (ok : ∀ x ∈ items, equation shake x.1 x.2.1 x.2.2 ≠ none) :
    ∃ rows, List.Forall₂ (inputRow shake) items rows := by
  induction items with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨row,h⟩ := row_exists _ _ _ (ok x (by simp))
    obtain ⟨rows,hs⟩ := ih fun y hy => ok y (List.mem_cons_of_mem _ hy)
    exact ⟨row :: rows,.cons h hs⟩

-- The only hypotheses concern the wire list and individual verification.
theorem wire_bound (items : List WireItem) (k : Nat) (count : items.length = k+1)
    (bad : ∃ item ∈ items, passes item = false) :
    (∀ draws, batch shake items draws = some false) ∨
    (let total := Nat.card {b : Fin k → Bytes // (batch shake items (List.ofFn b)).isSome = true}
     let accepted := Nat.card {b : Fin k → Bytes // batch shake items (List.ofFn b) = some true}
     total = (n-1)^k * 128^k ∧ accepted * (n-1) ≤ total) := by
  by_cases ok : ∀ x ∈ items, equation shake x.1 x.2.1 x.2.2 ≠ none
  · obtain ⟨rows,inputs⟩ := rows_exist _ ok
    have len := inputs.length_eq.symm.trans count
    cases rows with
    | nil => simp at len
    | cons head tail =>
      have eq : tail.length = k := Nat.succ.inj len
      subst k
      right
      apply draft_bound items head tail.get _ bad
      rw [List.ofFn_get]
      exact inputs
  push Not at ok
  obtain ⟨⟨pk,m,sig⟩,mem,failed⟩ := ok
  exact Or.inl fun draws => malformed shake items draws pk m sig mem failed

-- Include malformed rows in the deterministic case. Sampling errors
-- carry no Boolean and are covered separately by many_exact.
theorem trace_single {α : Type} (scalar : α → Nat) (point : α → Triple)
    (items : List WireItem) (draws : List Bytes) (ok : Bool)
    (trace : manyTrace scalar point items draws (some ok))
    (few : (items.map passes).count false ≤ 1) :
    batch shake items draws = some ok ∧
      (ok = true ↔ (items.map passes).count false = 0) := by
  refine ⟨many_exact _ _ _ _ _ trace,?_⟩
  rcases trace with ⟨eq,_,item,mem,r,s,bytes,w,hr,hs,parse⟩ | ⟨eq,_⟩ |
    ⟨rows,weights,ts,res,ordered,check,eq⟩
  · have failed : passes item = false := by
      rw [passes,bytes,verify,draft_prepare _ _ _ _ _ w hr hs]
      cases h : prepare shake item.1 item.2.1 r s with
      | none => rfl
      | some row => simp [h] at parse
    have present : false ∈ items.map passes := List.mem_map.mpr ⟨item,mem,failed⟩
    simp [Option.some.inj eq,List.count_eq_zero,present]
  · contradiction
  rw [Option.some.inj eq]
  exact (single_failure scalar point ts res items draws rows weights ordered check few).2

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.wire_bound, ``P521.Spec.Batch.trace_single] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
