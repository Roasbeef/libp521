import RoundModel
import KeySum
import ShareExact
import WeightExact

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

-- Bind both packed columns and the resulting nonce to the round.
theorem traced_round (sp : Profile) (m : Bytes) (xs : List Participant)
    (small : ∀ s ∈ xs, s.weight < n) (pk rx : Bytes) (b e : Nat)
    (trace : roundTrace sp pk m (sumPoints xs Participant.first)
      (sumPoints xs Participant.second) b e rx)
    (finite : (keySum xs).z ≠ 0)
    (parent : pk = pack ⟨(keySum xs).x*(keySum xs).z^(p-2)%p,
      (keySum xs).y*(keySum xs).z^(p-2)%p,1⟩)
    (checked : ∀ s ∈ xs, s.checked b e) :
    accepts sp pk m rx (be 66 (xs.foldl (fun z s => (z+s.z)%n) 0)) := by
  obtain ⟨aa,cc,first,second,binding,live,coord,challenge⟩ := trace
  subst pk b rx e
  exact (round_accepted sp m xs small aa cc finite first second live checked).2.2

private theorem parsed_point (q : Triple) (h : parsed q) : represents q.coords (Batch.value q) := by
  obtain ⟨bs,ok⟩ := h
  obtain ⟨y,ns,_,_,rep⟩ := decoded_represents bs q ok
  rw [Batch.value_eq _ _ rep]
  exact rep

noncomputable def RawSigner.participant (s : RawSigner) : Participant :=
  ⟨s.key,s.first,s.second,Batch.value s.key,Batch.value s.first,Batch.value s.second,s.weight,s.z⟩

theorem checked_round_accepted (sp : Profile) (pk m rx : Bytes) (xs : List RawSigner)
    (b e total : Nat) (h : checkedRound sp pk m rx xs b e total) :
    accepts sp pk m rx (be 66 total) := by
  obtain ⟨finite,parent,trace,ready,sum⟩ := h
  let ps := xs.map RawSigner.participant
  have matchKey : keySum ps = rawSum xs (fun s => s.key.scanDigits s.weight 130) := by
    unfold keySum sumPoints ps rawSum
    rw [List.foldl_map]
    rfl
  rw [sum]
  have totalEq : xs.foldl (fun z s => (z+s.z)%n) 0 = ps.foldl (fun z s => (z+s.z)%n) 0 := by
    unfold ps
    rw [List.foldl_map]
    rfl
  rw [totalEq]
  apply traced_round sp m ps _ pk rx b e _ _ _ _
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    exact (ready t ht).2.2.2.1
  · unfold sumPoints ps
    rw [List.foldl_map,List.foldl_map]
    exact trace
  · rw [matchKey]
    exact finite
  · rw [matchKey]
    exact parent
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨k,u,v,_,small,check⟩ := ready t ht
    exact ⟨parsed_point _ k,parsed_point _ u,parsed_point _ v,small,check⟩

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.traced_round, ``P521.Spec.Triple.checked_round_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
