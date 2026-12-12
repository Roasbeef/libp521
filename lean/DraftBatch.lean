import DraftVerify
import BatchDraws
import WeightExact

namespace P521.Spec.Batch
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

-- The executable draft keeps affine coordinates. The Go proof uses
-- projective triples and a separate weight for each equation.
noncomputable def draftRow (row : RawRow) : Equation :=
  ⟨affinePoint (value row.key),affinePoint (value row.nonce),row.response,row.challenge⟩

private theorem lift_even (bs : Bytes) (width : bs.size = 66) (ok : liftable bs) :
    liftX bs 0 = some (affinePoint (value (evenTriple bs))) := by
  obtain ⟨q,h⟩ := (liftable_iff bs).mp ok
  rw [value_eq _ _ (even_represents _ _ h)]
  obtain ⟨x,y,g,rfl,hx,hy⟩ := h
  rw [← hy]
  exact liftX_recovers bs x y g width hx

theorem draft_prepare (sp : Profile) (pk m r s : Bytes)
    (width : pk.size = 66) (hr : r.size = 66) (hs : s.size = 66) :
    equation sp pk m (r ++ s) = (prepare sp pk m r s).map draftRow := by
  have fields : (r ++ s).size = 132 := by simp [hr,hs]
  have left : (r ++ s).extract 0 66 = r := by rw [← hr,Array.extract_append_left]; simp
  have right : (r ++ s).extract 66 132 = s := by
    rw [show 132 = r.size+s.size by omega,← hr,Array.extract_append_right]
    simp
  have valid (bs : Bytes) (a : J) (h : liftX bs 0 = some a) : liftable bs := by
    obtain ⟨_,x,y,g,hx,even,_⟩ := liftX_sound bs 0 a h
    exact (liftable_iff bs).mpr ⟨.some _ _ g,x,y,g,rfl,hx,even⟩
  unfold prepare
  by_cases good : num s < n ∧ liftable pk ∧ liftable r
  · rw [ite_eq_left good]
    simp only [equation,fields,left,right,guard_true,pure_bind,
      lift_even pk width good.2.1,lift_even r hr good.2.2,good.1]
    rfl
  rw [ite_eq_right good]
  simp only [equation,fields,left,right,guard_true,pure_bind]
  cases a : liftX pk 0 with
  | none => rfl
  | some key =>
    cases b : liftX r 0 with
    | none => rfl
    | some nonce =>
      have bad : ¬num s < n := fun h => good ⟨h,valid _ _ a,valid _ _ b⟩
      unfold guard
      rw [ite_eq_right bad]
      rfl

private theorem same_point (q r : curve.Point) :
    let a := affinePoint q
    let b := affinePoint r
    (a.z == b.z && (a.z == 0 || (a.x == b.x && a.y == b.y))) = true ↔ q = r := by
  have inj (x y : K) : x.val = y.val ↔ x = y := (ZMod.val_injective _).eq_iff
  cases q <;> cases r <;> simp [affinePoint,inj]

private theorem draft_sum (rows : List WeightedRow) :
    plus (((rows.map Prod.snd).zip (rows.map (draftRow ∘ Prod.fst))).flatMap
      fun (a,t) => [times a t.nonce,times (a*t.e) t.key]) =
        affinePoint ((rows.map interpret).map right).sum := by
  let terms := fun r : WeightedRow =>
    [r.2 • value r.1.nonce,(r.2*r.1.challenge) • value r.1.key]
  have layout : (((rows.map Prod.snd).zip (rows.map (draftRow ∘ Prod.fst))).flatMap
      fun (a,t) => [times a t.nonce,times (a*t.e) t.key]) =
        (rows.flatMap terms).map affinePoint := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.zip_cons_cons,List.flatMap_cons,List.cons_append,
        List.nil_append,ih,terms,draftRow,Function.comp_apply,times_correct]
  rw [layout,plus_correct]
  congr 1
  clear layout
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.map_cons,List.sum_cons]
    simp only [List.sum_cons,List.sum_nil,add_zero,right,interpret,
      reduce_action _ (all_killed _)]

private theorem draft_left (rows : List WeightedRow) :
    (((rows.map Prod.snd).zip (rows.map (draftRow ∘ Prod.fst))).map
      fun (a,t) => a*t.response) = (rows.map interpret).map left := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.map_cons,ih]
    rfl

-- Keep the sampling premise separate from the group calculation.
-- Both algorithms consume the rows in input order, with weight one
-- in the first slot. The comparison includes two sums at infinity.
theorem batch_result (sp : Profile) (items : List (Bytes × Bytes × Bytes))
    (draws : List Bytes) (weights : List Nat) (rows : List WeightedRow)
    (nonempty : items.isEmpty = false)
    (parsed : items.mapM (fun (k,m,sig) => equation sp k m sig) =
      some (rows.map (draftRow ∘ Prod.fst)))
    (sampled : (draws.take (rows.length-1)).mapM coefficient = some weights)
    (order : 1 :: weights = rows.map Prod.snd) :
    batch sp items draws = some (decide
      (((rows.map interpret).map fun row => row.weight • residual row).sum = 0)) := by
  have count := congrArg List.length order
  simp only [List.length_map,List.length_cons] at count
  unfold batch
  simp only [nonempty,Bool.false_eq_true,ite_false,parsed,Option.pure_def,
    Option.bind_eq_bind,Option.bind_some,List.length_map,sampled,count,guard_true]
  rw [order,draft_left,draft_sum,base_affine _ (Nat.mod_lt _ prime_n.pos)]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← aggregate,sub_eq_zero]
  exact same_point _ _

def inputRow (sp : Profile) (item : Bytes × Bytes × Bytes) (row : WeightedRow) :=
  ∃ r s, item.2.2 = r ++ s ∧ item.1.size = 66 ∧ r.size = 66 ∧ s.size = 66 ∧
    prepare sp item.1 item.2.1 r s = some row.1

theorem parsed_rows (items : List (Bytes × Bytes × Bytes)) (rows : List WeightedRow)
    (inputs : List.Forall₂ (inputRow shake) items rows) :
    items.mapM (fun (k,m,sig) => equation shake k m sig) =
      some (rows.map (draftRow ∘ Prod.fst)) := by
    induction inputs with
    | nil => rfl
    | @cons item row items rows one _ ih =>
      obtain ⟨r,s,wire,w,hr,hs,prepared⟩ := one
      rcases item with ⟨pk,m,sig⟩
      dsimp only at wire w prepared
      subst sig
      rw [List.mapM_cons,ih]
      simp only [draft_prepare shake pk m r s w hr hs,prepared]
      rfl

-- Index the premise by position. Membership alone would permit
-- dropping a row, repeating one or swapping two weights.
theorem batch_agrees {α : Type} (scalar : α → Nat) (point : α → Triple)
    (ts : List α) (ok : Bool) (items : List (Bytes × Bytes × Bytes))
    (draws : List Bytes) (weights : List Nat) (rows : List WeightedRow)
    (inputs : List.Forall₂ (inputRow shake) items rows)
    (sampled : (draws.take (rows.length-1)).mapM coefficient = some weights)
    (order : 1 :: weights = rows.map Prod.snd)
    (bounds : ∀ r ∈ rows, r.2 < n)
    (check : weightedCheck scalar point ts rows ok) :
    batch shake items draws = some ok := by
  have ready : ∀ row ∈ rows, row.2 < n ∧
      ∃ pk m r s, prepare shake pk m r s = some row.1 ∧ r.size = 66 := by
    intro row hr
    have present : ∃ item, inputRow shake item row := by
      clear check bounds order sampled
      induction inputs with
      | nil => contradiction
      | cons one _ ih =>
        rcases List.mem_cons.mp hr with rfl | tail
        · exact ⟨_,one⟩
        exact ih tail
    obtain ⟨item,h⟩ := present
    obtain ⟨r,s,_,_,width,_,eq⟩ := h
    exact ⟨bounds _ hr,_,_,r,s,eq,width⟩
  have accepted := prepared_batch_exact scalar point ts rows ok check ready
  have nonempty : items.isEmpty = false := by
    have len := inputs.length_eq
    have count := congrArg List.length order
    simp only [List.length_map,List.length_cons] at count
    cases items <;> simp_all only [List.length_nil,List.isEmpty_cons]
    omega
  have parsed := parsed_rows items rows inputs
  rw [batch_result shake items draws weights rows nonempty parsed sampled order]
  congr 1
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,accepted])

-- The caller supplies the reader transcript. The Go theorem checks
-- every position and derives the masked weights from those bytes.
theorem ordered_result {α : Type} (scalar : α → Nat) (point : α → Triple)
    (ts : List α) (ok : Bool) (items : List WireItem) (draws : List Bytes)
    (rows : List WeightedRow) (weights : List Nat)
    (trace : orderedDraws items draws rows weights)
    (check : weightedCheck scalar point ts rows ok) :
    batch shake items draws = some ok := by
  obtain ⟨len,position,count,sampled,order,bounds⟩ := trace
  apply batch_agrees scalar point ts ok items draws weights rows _ _ order bounds check
  · exact List.forall₂_iff_get.mpr ⟨len,position⟩
  · rw [← count,Nat.add_sub_cancel,List.take_length]
    exact sampled

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.draft_prepare, ``P521.Spec.Batch.batch_result,
      ``P521.Spec.Batch.parsed_rows, ``P521.Spec.Batch.batch_agrees, ``P521.Spec.Batch.ordered_result] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
