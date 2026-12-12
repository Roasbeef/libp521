import BatchMask

namespace P521.Spec.Batch

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000

private theorem sampled {k : Nat} (b : Fin k → Bytes) (w : Fin k → Draw)
    (h : ∀ i, coefficient (b i) = some (w i).val.succ) :
    (List.ofFn b).mapM coefficient = some (List.ofFn fun i => (w i).val.succ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.mapM_cons,h 0,
      ih (fun i => b i.succ) (fun i => w i.succ) (fun i => h i.succ)]
    rfl

private theorem legal (b : Bytes) (ok : coefficient b ≠ none) :
    ∃ w : Draw, coefficient b = some w.val.succ := by
  cases eq : coefficient b with
  | none => contradiction
  | some x =>
    unfold coefficient at eq
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨_,good,out⟩ := Option.bind_eq_some_iff.mp rest
    have valid : 0 < x ∧ x < n := by
      rw [← Option.some.inj out]
      unfold guard at good
      split at good
      · assumption
      contradiction
    exact ⟨⟨x-1,by omega⟩,by simp [Nat.sub_add_cancel valid.1]⟩

-- Change the weights without changing any equation or challenge.
private theorem reweight {k : Nat} (items : List WireItem) (head : WeightedRow)
    (tail : Fin k → WeightedRow)
    (live : items.isEmpty = false)
    (parsed : items.mapM (fun (p,m,s) => equation shake p m s) =
      some ((head :: List.ofFn tail).map (draftRow ∘ Prod.fst)))
    (b : Fin k → Bytes) (w : Fin k → Draw)
    (h : ∀ i, coefficient (b i) = some (w i).val.succ) :
    ∃ ok, batch shake items (List.ofFn b) = some ok ∧
      (ok = true ↔ cancels (residual (interpret head))
        (fun i => residual (interpret (tail i))) w) := by
  let rows : List WeightedRow :=
    (head.1,1) :: List.ofFn fun i => ((tail i).1,(w i).val.succ)
  have inputs : items.mapM (fun (p,m,s) => equation shake p m s) =
      some (rows.map (draftRow ∘ Prod.fst)) := by
    rw [parsed]
    simp only [rows,List.map_cons,List.map_ofFn,Function.comp_def]
  have order : 1 :: List.ofFn (fun i => (w i).val.succ) = rows.map Prod.snd := by
    simp only [rows,List.map_cons,List.map_ofFn,Function.comp_def]
  rw [batch_result shake _ _ _ rows live inputs (by
    simpa only [rows,List.length_cons,List.length_ofFn,Nat.add_sub_cancel,
      List.take_of_length_le (show (List.ofFn b).length ≤ k by simp)] using sampled b w h) order]
  refine ⟨_,rfl,?_⟩
  rw [decide_eq_true_eq]
  simp only [rows,List.map_cons,List.map_ofFn,List.sum_cons,List.sum_ofFn,Function.comp_def]
  simp only [interpret,residual,one_smul,cancels]

private theorem samples_iff {k : Nat} (items : List WireItem) (head : WeightedRow)
    (tail : Fin k → WeightedRow)
    (count : items.length = k+1)
    (parsed : items.mapM (fun (p,m,s) => equation shake p m s) =
      some ((head :: List.ofFn tail).map (draftRow ∘ Prod.fst)))
    (b : Fin k → Bytes) :
    let accept := cancels (residual (interpret head)) (fun i => residual (interpret (tail i)))
    (batch shake items (List.ofFn b) = some true ↔ samples accept b) ∧
      ((batch shake items (List.ofFn b)).isSome = true ↔ samples (fun _ => True) b) := by
  intro accept
  have live : items.isEmpty = false := by
    cases items
    · simp at count
    · rfl
  by_cases good : ∀ i, coefficient (b i) ≠ none
  · choose w hw using fun i => legal _ (good i)
    obtain ⟨ok,res,correct⟩ := reweight items head tail live parsed b w hw
    rw [res]
    refine ⟨⟨fun h => ⟨w,correct.mp (Option.some.inj h),hw⟩,?_⟩,
      ⟨fun _ => ⟨w,trivial,hw⟩,fun _ => rfl⟩⟩
    rintro ⟨v,pass,hv⟩
    obtain ⟨_,eq,iff⟩ := reweight items head tail live parsed b v hv
    rw [iff.mpr pass] at eq
    exact res.symm.trans eq
  push Not at good
  obtain ⟨i,invalid⟩ := good
  have failed : batch shake items (List.ofFn b) = none := by
    apply (draw_failure _ _ _ _ live parsed).mpr
    right
    rw [count,Nat.add_sub_cancel,List.take_of_length_le (by simp)]
    exact ⟨b i,List.mem_ofFn.mpr ⟨i,rfl⟩,invalid⟩
  have impossible (allow : (Fin k → Draw) → Prop) : ¬ samples allow b := by
    rintro ⟨w,_,h⟩
    rw [h] at invalid
    contradiction
  simp [failed,impossible]

-- Fix the wire list before varying the reader. Each successful tuple
-- yields a Boolean. A rejected draw contributes to neither count.
theorem draft_bound {k : Nat} (items : List WireItem) (head : WeightedRow)
    (tail : Fin k → WeightedRow)
    (inputs : List.Forall₂ (inputRow shake) items (head :: List.ofFn tail))
    (bad : ∃ item ∈ items, passes item = false) :
    let total := Nat.card {b : Fin k → Bytes // (batch shake items (List.ofFn b)).isSome = true}
    let accepted := Nat.card {b : Fin k → Bytes // batch shake items (List.ofFn b) = some true}
    total = (n-1)^k * 128^k ∧ accepted * (n-1) ≤ total := by
  have count : items.length = k+1 := by simpa using inputs.length_eq
  have spec := samples_iff items head tail count (parsed_rows _ _ inputs)
  have invalid : residual (interpret head) ≠ 0 ∨ ∃ i, residual (interpret (tail i)) ≠ 0 := by
    obtain ⟨row,mem,nz⟩ := failed_row items _ inputs bad
    rw [List.map_cons,List.map_ofFn] at mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Or.inl nz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp rest
    exact Or.inr ⟨i,nz⟩
  dsimp only
  simp only [fun b => (spec b).1, fun b => (spec b).2]
  refine ⟨?_,byte_bound _ _ invalid⟩
  have all : Nat.card {w : Fin k → Draw // True} = Nat.card (Fin k → Draw) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))
  rw [samples_count,all,Nat.card_fun,Nat.card_fin,Nat.card_fin]

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  let deps ← liftCoreM (collectAxioms ``P521.Spec.Batch.draft_bound)
  let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "draft_bound uses unexpected axioms {extra}"
