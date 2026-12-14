import HDPath

namespace P521.Spec.HD
open Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

-- Construct a transcript before appealing to its uniqueness. A
-- normal child needs a finite parent even when the child is zero.
private theorem private_exists (sp : Profile) (p : Node) (i : Nat) (good : valid p) :
    ∃ out, privateStep sp (wire (be 66) p) i out := by
  have path : ∃ label input, privateInput (be 66 p.1) i label input := by
    by_cases h : 2^31 ≤ i
    · exact ⟨_,_,by rw [privateInput,ite_eq_left h]; exact ⟨rfl,rfl⟩⟩
    have enc := compressed_agreement p.1 good.1 good.2
    unfold compressedBytes at enc
    split at enc
    · contradiction
    rename_i finite
    have dec := num_be 66 p.1 (lt_trans good.1 (by decide))
    refine ⟨"hd/normal",compressed p.1,?_⟩
    rw [privateInput,ite_eq_right h,dec]
    exact ⟨rfl,finite,(Option.some.inj enc).symm⟩
  obtain ⟨label,input,h⟩ := path
  let next := split sp label [p.2,if 2^31 ≤ i then input else packSEC input,be 4 i]
  let t := be 66 next.1
  let d := be 66 ((num (be 66 p.1)+num t)%n)
  refine ⟨if d = Array.replicate 66 (0 : UInt8) then none else some (d,next.2),
    label,input,h,t,next.2,rfl,rfl,?_⟩
  have dec := num_be 66 p.1 (lt_trans good.1 (by decide))
  have small : num (be 66 p.1) < n := dec.symm ▸ good.1
  have ht := (split_tweak sp label [p.2,if 2^31 ≤ i then input else packSEC input,be 4 i] t rfl).2
  split
  case isFalse bad => exact False.elim (bad ⟨small,ht⟩)
  exact ⟨d,rfl,rfl⟩

private theorem public_exists (sp : Profile) (p : Node) (i : Nat) :
    ∃ out, publicStep sp (wire compressed p) i out := by
  unfold publicStep
  by_cases low : i < 2^31
  · simp only [ite_eq_left low,wire,compressed]
    generalize base p.1 = q
    let tag := 2+(q.y%2).toUInt8
    let bs := be 66 q.x
    suffices h : ∃ out, publicTrace sp tag bs p.2 i out by
      obtain ⟨out,trace⟩ := h
      exact ⟨out,tag,bs,rfl,trace⟩
    unfold publicTrace
    dsimp only
    let node := split sp "hd/normal" [p.2,packSEC (#[tag] ++ bs),be 4 i]
    rw [exists_comm]
    refine ⟨be 66 node.1,?_⟩
    rw [exists_comm]
    refine ⟨node.2,?_⟩
    simp only [node,true_and]
    split <;> exact ⟨_,rfl⟩
  exact ⟨none,by rw [ite_eq_right low]⟩

-- Each normal path has both traces. When one step cancels the
-- parent, neither transcript needs witnesses for later children.
theorem normal_traces (sp : Profile) (parent : Node) (path : List Nat)
    (good : valid parent) (normal : ∀ i ∈ path, i < 2^31) :
    let out := derivePath sp parent path
    walk (privateStep sp) (wire (be 66) parent) path (out.map (wire (be 66))) ∧
    walk (publicStep sp) (wire compressed parent) path (out.map (wire compressed)) := by
  induction path generalizing parent with
  | nil => exact ⟨rfl,rfl⟩
  | cons i tail ih =>
    have low := normal i (by simp)
    obtain ⟨priv,first⟩ := private_exists sp parent i good
    obtain ⟨pub,second⟩ := public_exists sp parent i
    have dec := num_be 66 parent.1 (lt_trans good.1 (by decide))
    have a := privateTrace_exact sp (be 66 parent.1) parent.2 i priv (by simp [be])
      (by rw [dec]; exact good.1) (by rw [dec]; exact good.2) first
    rw [dec] at a
    have second' := second
    rw [publicStep,ite_eq_left low] at second'
    obtain ⟨tag,bs,bytes,trace⟩ := second'
    have b := publicTrace_exact sp parent.1 tag bs parent.2 i pub good.1 good.2 low bytes trace
    dsimp only at a b ⊢
    subst priv pub
    rw [derivePath]
    by_cases zero : (child sp parent i).1 = 0
    · rw [ite_eq_left zero] at first second ⊢
      exact ⟨⟨none,first,rfl⟩,⟨none,second,rfl⟩⟩
    rw [ite_eq_right zero] at first second ⊢
    have both := ih _ ⟨Nat.mod_lt _ prime_n.pos,zero⟩ (fun j hj => normal j (by simp [hj]))
    exact ⟨⟨_,first,both.1⟩,⟨_,second,both.2⟩⟩

end P521.Spec.HD

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HD.normal_traces] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
