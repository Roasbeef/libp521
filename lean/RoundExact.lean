import RoundModel
import KeySum
import ShareExact
import WeightExact

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem secBytes_iff (q : Triple) (bs : Bytes) :
    secBytes q bs ↔ compressedBytes q = some bs := by
  unfold secBytes compressedBytes
  split
  · rename_i zero
    simp only [zero,ne_eq,not_true_eq_false,false_and,reduceCtorEq]
  · rename_i finite
    rw [and_iff_right finite,Option.some.injEq,eq_comm]

-- Substitute the actual binding, nonce sign and challenge returned
-- by the round into the aggregate equation.
theorem traced_round (sp : Profile) (m : Bytes) (xs : List Participant)
    (raw : Participant → Nat) (small : ∀ s ∈ xs, raw s < n)
    (pk rx : Bytes) (b e odd : Nat)
    (trace : roundTrace sp pk m (sumPoints xs Participant.first)
      (sumPoints xs Participant.second) b e odd rx)
    (finite : (keySum xs raw).z ≠ 0)
    (parent : pk = be 66 ((keySum xs raw).x*(keySum xs raw).z^(p-2)%p))
    (adjust : ∀ s ∈ xs, s.weight = signed (raw s)
      ((keySum xs raw).y*(keySum xs raw).z^(p-2)%p))
    (checked : ∀ s ∈ xs, s.checked b e odd) :
    accepts sp pk m rx (be 66 (xs.foldl (fun z s => (z+s.z)%n) 0)) := by
  obtain ⟨aa,cc,first,second,binding,live,coord,sign,challenge⟩ := trace
  subst pk b rx e odd
  exact (round_accepted sp m xs raw small aa cc finite
    ((secBytes_iff _ _).mp first) ((secBytes_iff _ _).mp second) live adjust checked).2.2

private theorem parsed_point (q : Triple) (h : parsed q) : represents q.coords (Batch.value q) := by
  obtain ⟨tag,bs,ok⟩ := h
  obtain ⟨y,ns,_,_,rep⟩ := decoded_represents tag bs q ok
  rw [Batch.value_eq _ _ rep]
  exact rep

noncomputable def RawSigner.participant (s : RawSigner) : Participant :=
  ⟨s.key,s.first,s.second,Batch.value s.key,Batch.value s.first,Batch.value s.second,s.weight,s.z⟩

private theorem undo_weight (w y : Nat) (small : w < n) : signed (signed w y) y = w := by
  unfold signed
  split
  · rfl
  by_cases zero : w = 0
  · simp [zero]
  rw [Nat.mod_eq_of_lt (show n-w < n by omega),Nat.sub_sub_self small.le,Nat.mod_eq_of_lt small]

-- The aggregate sign is an involution. Recovering the unadjusted
-- coefficient from a participant avoids assuming distinct responses.
theorem checked_round_accepted (sp : Profile) (pk m rx : Bytes) (xs : List RawSigner)
    (b e odd total : Nat) (h : checkedRound sp pk m rx xs b e odd total) :
    accepts sp pk m rx (be 66 total) := by
  obtain ⟨finite,parent,trace,ready,sum⟩ := h
  let q := rawSum xs fun s => s.key.scanDigits s.coefficient 130
  let parity := q.y*q.z^(p-2)%p
  let raw := fun s : Participant => signed s.weight parity
  let ps := xs.map RawSigner.participant
  have recovered (s : RawSigner) (hs : s ∈ xs) : raw s.participant = s.coefficient := by
    obtain ⟨_,_,_,small,adjust,_⟩ := ready s hs
    change signed s.weight parity = _
    rw [adjust]
    exact undo_weight _ _ small
  have matchKey : keySum ps raw = q := by
    unfold keySum sumPoints ps q rawSum
    have terms : ps.map (fun s => s.key.scanDigits (raw s) 130) =
        xs.map (fun s => s.key.scanDigits s.coefficient 130) := by
      unfold ps
      rw [List.map_map]
      apply List.map_congr_left
      intro s hs
      simp only [Function.comp_apply,recovered s hs]
      rfl
    have eq := congrArg (fun ts => List.foldl Triple.sum (⟨0,1,0⟩ : Triple) ts) terms
    simp only [List.foldl_map] at eq
    exact eq
  rw [sum]
  have totalEq : xs.foldl (fun z s => (z+s.z)%n) 0 = ps.foldl (fun z s => (z+s.z)%n) 0 := by
    unfold ps
    rw [List.foldl_map]
    rfl
  rw [totalEq]
  apply traced_round sp m ps raw _ pk rx b e odd _ _ _ _ _
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    rw [recovered t ht]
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
    rw [recovered t ht,matchKey]
    exact (ready t ht).2.2.2.2.1
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
    obtain ⟨k,u,v,_,_,small,check⟩ := ready t ht
    exact ⟨parsed_point _ k,parsed_point _ u,parsed_point _ v,small,check⟩

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.traced_round, ``P521.Spec.Triple.checked_round_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
