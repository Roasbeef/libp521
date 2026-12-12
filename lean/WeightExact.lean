import WeightModel
import RowExact
import BatchEquation

namespace P521.Spec.Batch

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

-- Only represented triples enter the scan. Uniqueness makes the
-- choice of witness immaterial, including at infinity.
noncomputable def value (q : Triple) : curve.Point := by
  classical
  exact if h : ∃ p, represents q.coords p then h.choose else 0

theorem value_eq (q : Triple) (p : curve.Point) (h : represents q.coords p) :
    value q = p := by
  unfold value
  have ok : ∃ p, represents q.coords p := ⟨p,h⟩
  rw [dite_eq_left ok]
  exact (Triple.equal_correct _ _ ok.choose_spec h).mp ⟨rfl,rfl⟩

noncomputable def interpret (r : WeightedRow) : Item :=
  ⟨value r.1.key,value r.1.nonce,r.1.response,r.1.challenge,r.2⟩

def represented (r : WeightedRow) :=
  represents r.1.key.coords (value r.1.key) ∧
  represents r.1.nonce.coords (value r.1.nonce)

theorem prepared_valid (sp : Profile) (pk m r s : Bytes) (width : r.size = 66)
    (row : RawRow) (weight : Nat) (h : prepare sp pk m r s = some row) :
    represented (row,weight) ∧
    (Triple.accepts sp pk m r s ↔ valid (interpret (row,weight))) := by
  have proof := prepare_exact sp pk m r s width weight
  rw [h] at proof
  obtain ⟨key,nonce,hk,hr,_,_,iff⟩ := proof
  simp only [represented,interpret,value_eq _ _ hk,value_eq _ _ hr]
  exact ⟨⟨hk,hr⟩,iff⟩

private theorem layout (rows : List WeightedRow) :
    (contributions rows).map (fun p => (p.1,value p.2)) = terms (rows.map interpret) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [contributions,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,terms] at ih ⊢
    rw [ih]
    rfl

private theorem all_terms (rows : List WeightedRow) (ok : ∀ r ∈ rows, represented r) :
    ∀ t ∈ contributions rows, represents t.2.coords (value t.2) := by
  intro t ht
  obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact (ok r hr).2
  · exact (ok r hr).1

theorem weighted_exact {α : Type} (scalar : α → Nat) (point : α → Triple)
    (xs : List α) (rows : List WeightedRow) (ok : Bool)
    (ready : ∀ r ∈ rows, represented r ∧ r.2 < n)
    (check : weightedCheck scalar point xs rows ok) :
    ok = true ↔ ((rows.map interpret).map fun row => row.weight • residual row).sum = 0 := by
  obtain ⟨order,test⟩ := check
  have rep : ∀ x ∈ xs, represents (point x).coords (value (point x)) := by
    intro x hx
    apply all_terms rows (fun r hr => (ready r hr).1) (scalar x,point x)
    rw [← order]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  have eq := congrArg (List.map fun p => (p.1,value p.2)) order
  rw [layout,List.map_map] at eq
  have bounds : ∀ r ∈ rows.map interpret, r.weight < n := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact (ready x hx).2
  have group := weighted_equation scalar point (value ∘ point) xs _ rep eq bounds
  dsimp only at test group
  rw [test,decide_eq_true_eq]
  rw [List.foldl_map] at group
  exact group

-- Successful row preparation supplies both representation witnesses.
-- The conclusion concerns the sampled weights, with no distribution
-- assumption on the reader.
theorem prepared_batch_exact {α : Type} (scalar : α → Nat) (point : α → Triple)
    (xs : List α) (rows : List WeightedRow) (ok : Bool)
    (check : weightedCheck scalar point xs rows ok)
    (ready : ∀ row ∈ rows, row.2 < n ∧
      ∃ pk m r s, prepare shake pk m r s = some row.1 ∧ r.size = 66) :
    ok = true ↔ ((rows.map interpret).map fun row => row.weight • residual row).sum = 0 := by
  apply weighted_exact scalar point xs rows ok _ check
  intro row hr
  obtain ⟨small,pk,m,r,s,h,width⟩ := ready row hr
  exact ⟨(prepared_valid shake pk m r s width row.1 row.2 h).1,small⟩

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.prepared_valid, ``P521.Spec.Batch.weighted_exact,
      ``P521.Spec.Batch.prepared_batch_exact] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
