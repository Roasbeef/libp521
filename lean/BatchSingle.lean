import BatchCases

namespace P521.Spec.Batch

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

def passes (item : WireItem) := verify shake item.1 item.2.1 item.2.2

private theorem positive (ds : List Bytes) (ws : List Nat)
    (samples : ds.mapM coefficient = some ws) : ∀ w ∈ ws, 0 < w := by
  induction ds generalizing ws with
  | nil => simp at samples; subst ws; simp
  | cons d ds ih =>
    rw [List.mapM_cons] at samples
    cases h : coefficient d with
    | none => simp [h] at samples
    | some w =>
      cases t : ds.mapM coefficient with
      | none => simp [h,t] at samples
      | some tail =>
        simp [h,t] at samples
        rw [← samples]
        refine List.forall_mem_cons.mpr ⟨?_,ih _ t⟩
        unfold coefficient at h
        obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨_,good,out⟩ := Option.bind_eq_some_iff.mp rest
        rw [← Option.some.inj out]
        unfold guard at good
        split at good
        · exact (by assumption : 0 < num d % 2^521 ∧ num d % 2^521 < n).1
        contradiction

private theorem contribution (item : WireItem) (row : WeightedRow)
    (input : inputRow shake item row) (pos : 0 < row.2) (bound : row.2 < n) :
    (interpret row).weight • residual (interpret row) = 0 ↔ passes item = true := by
  obtain ⟨r,s,bytes,w,hr,hs,prepared⟩ := input
  rw [passes,bytes,verify_iff _ _ _ _ _ w hr hs,
    (prepared_valid shake _ _ _ _ hr row.1 row.2 prepared).2]
  have zero : valid (interpret row) ↔ residual (interpret row) = 0 :=
    sub_eq_zero.symm
  rw [zero]
  constructor
  · intro eq
    by_contra bad
    have cancel := unique_weight _ 0 bad bound (show 0 < n from prime_n.pos)
      (by rw [add_zero]; exact eq) (by simp)
    exact pos.ne' cancel
  intro eq
  rw [eq,nsmul_zero]

private theorem count_failures (items : List WireItem) (rows : List WeightedRow)
    (inputs : List.Forall₂ (inputRow shake) items rows)
    (bounds : ∀ r ∈ rows, 0 < r.2 ∧ r.2 < n)
    (few : (items.map passes).count false ≤ 1) :
    ((rows.map interpret).map fun row => row.weight • residual row).sum = 0 ↔
      (items.map passes).count false = 0 := by
  induction inputs with
  | nil => simp
  | @cons item row items rows one _ ih =>
    obtain ⟨pos,small⟩ := bounds row (by simp)
    have term := contribution _ _ one pos small
    simp only [List.map_cons,List.sum_cons,List.count_cons] at few ⊢
    have rest := ih (fun r h => bounds r (by simp [h])) (by omega)
    cases h : passes item with
    | true =>
      rw [term.mpr h,zero_add,rest]
      simp
    | false =>
      simp [h] at few
      rw [rest.mpr few,add_zero,term,h]
      simp

theorem ordered_facts (items : List WireItem) (draws : List Bytes)
    (rows : List WeightedRow) (weights : List Nat)
    (trace : orderedDraws items draws rows weights) :
    List.Forall₂ (inputRow shake) items rows ∧
    (∀ r ∈ rows, represented r ∧ r.2 < n) ∧
    (∀ r ∈ rows, 0 < r.2 ∧ r.2 < n) := by
  obtain ⟨len,position,_,sampled,order,bounds⟩ := trace
  have inputs : List.Forall₂ (inputRow shake) items rows :=
    List.forall₂_iff_get.mpr ⟨len,position⟩
  have ready : ∀ r ∈ rows, represented r ∧ r.2 < n := by
    intro row hr
    refine ⟨?_,bounds row hr⟩
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
    obtain ⟨r,s,_,_,width,_,eq⟩ := position i (by omega) hi
    exact (prepared_valid shake _ _ r s width _ _ eq).1
  refine ⟨inputs,ready,?_⟩
  intro row hr
  refine ⟨?_,bounds row hr⟩
  have mem : row.2 ∈ rows.map Prod.snd := List.mem_map_of_mem hr
  rw [← order] at mem
  rcases List.mem_cons.mp mem with one | later
  · rw [one]; decide
  exact positive _ _ sampled _ later

-- After parsing and sampling succeed, one bad signature cannot
-- cancel with any of the valid signatures, wherever it appears.
theorem single_failure {α : Type} (scalar : α → Nat) (point : α → Triple)
    (ts : List α) (ok : Bool) (items : List WireItem) (draws : List Bytes)
    (rows : List WeightedRow) (weights : List Nat)
    (trace : orderedDraws items draws rows weights)
    (check : weightedCheck scalar point ts rows ok)
    (few : (items.map passes).count false ≤ 1) :
    batch shake items draws = some ok ∧
      (ok = true ↔ (items.map passes).count false = 0) := by
  refine ⟨ordered_result _ _ _ _ _ _ _ _ trace check,?_⟩
  obtain ⟨inputs,ready,bounds⟩ := ordered_facts _ _ _ _ trace
  rw [weighted_exact scalar point ts rows ok ready check]
  exact count_failures _ _ inputs bounds few

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.ordered_facts, ``P521.Spec.Batch.single_failure] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
