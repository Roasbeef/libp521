import BatchCases
import BatchOutcome

namespace P521.Spec.Batch

private theorem parser (item : WireItem) (ok : Bool) (h : parsesAs item ok) :
    (equation shake item.1 item.2.1 item.2.2).isSome = ok := by
  obtain ⟨r,s,bytes,w,hr,hs,result⟩ := h
  rw [bytes,draft_prepare _ _ _ _ _ w hr hs,Option.isSome_map]
  exact result

private theorem equations (items : List WireItem)
    (ready : ∀ x ∈ items, parsesAs x true) :
    ∃ eqs, items.mapM (fun (k,m,sig) => equation shake k m sig) = some eqs := by
  induction items with
  | nil => exact ⟨[],rfl⟩
  | cons item items ih =>
    obtain ⟨eqs,rest⟩ := ih (fun x h => ready _ (List.mem_cons_of_mem _ h))
    obtain ⟨eq,head⟩ := Option.isSome_iff_exists.mp (parser item true (ready _ (by simp)))
    rw [List.mapM_cons,rest]
    exact ⟨eq :: eqs,by simp [head]⟩

theorem many_exact {α : Type} (scalar : α → Nat) (point : α → Triple)
    (items : List WireItem) (draws : List Bytes) (out : Option Bool)
    (trace : manyTrace scalar point items draws out) :
    batch shake items draws = out := by
  rcases trace with ⟨rfl,rfl,x,mem,bad⟩ | ⟨rfl,len,ready,failure⟩ |
    ⟨rows,weights,ts,ok,ordered,check,rfl⟩
  · exact malformed _ _ _ _ _ _ mem (by simpa using parser _ _ bad)
  · obtain ⟨eqs,parsed⟩ := equations items ready
    have live : items.isEmpty = false := by cases items <;> simp_all
    apply (draw_failure _ _ _ eqs live parsed).mpr
    rcases failure with rfl | ⟨ds,b,rfl,room,rejected⟩
    · left; simp; omega
    right
    rw [List.take_of_length_le (by simp; omega)]
    exact ⟨b,by simp,rejected⟩
  exact ordered_result _ _ _ _ _ _ _ _ ordered check

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.many_exact] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
