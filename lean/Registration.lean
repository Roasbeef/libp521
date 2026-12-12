import SessionExact

namespace P521.Spec.Triple

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

private theorem unique_loop (xs acc : List Bytes) (ok : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => simpa [List.eraseDupsBy.loop]
  | cons x xs ih =>
    rw [List.eraseDupsBy.loop]
    split
    · exact ih acc ok
    apply ih
    simp_all
    grind

def readable (p : Bytes) :=
  p.size = 134 ∧ (unpack (p.extract 0 67)).isSome = true ∧
    (unpack (p.extract 67 134)).isSome = true

private theorem mapped {α β : Type} (f : α → Option β) (xs : List α)
    (ys : List β) (ok : xs.mapM f = some ys) : ∀ x ∈ xs, (f x).isSome = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨zs,tail,_⟩ := Option.bind_eq_some_iff.mp rest
    exact List.forall_mem_cons.mpr ⟨by simp [one],ih zs tail⟩

private theorem admit_peers (t : Secrets) (peers : List Bytes)
    (room : peers.length < t.group.keys.length) (unique : (t.pair :: peers).Nodup)
    (valid : ∀ p ∈ peers, readable p) :
    peers.foldlM (register t) [] = some peers := by
  induction peers using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [← List.cons_append] at unique
    obtain ⟨prev,_,apart⟩ := List.nodup_append.mp unique
    have fresh : x ∉ t.pair :: xs := fun h => apart _ h x (by simp) rfl
    simp at fresh
    obtain ⟨width,left,right⟩ := valid x (by simp)
    have len : xs.length + 1 < t.group.keys.length := by simpa using room
    rw [List.foldlM_append,ih (by omega) prev (fun p h => valid p (by simp [h]))]
    obtain ⟨_,a⟩ := Option.isSome_iff_exists.mp left
    obtain ⟨_,b⟩ := Option.isSome_iff_exists.mp right
    simp [register,guard,len,width,fresh.1,fresh.2,a,b]

private theorem prepared (sp : Profile) (g : Roster) (m : Bytes)
    (pairs : List Bytes) (r : Round) (ok : Spec.prepare sp g m pairs = some r) :
    pairs.length = g.keys.length ∧ pairs.Nodup ∧ ∀ p ∈ pairs, readable p := by
  unfold Spec.prepare at ok
  obtain ⟨_,guarded,rest⟩ := Option.bind_eq_some_iff.mp ok
  have h : pairs.length = g.keys.length ∧ pairs.eraseDups = pairs := by
    unfold guard at guarded
    split at guarded
    · assumption
    contradiction
  obtain ⟨points,parsed,_⟩ := Option.bind_eq_some_iff.mp rest
  refine ⟨h.1,?_,?_⟩
  · rw [← h.2]
    exact unique_loop pairs [] (by simp)
  intro p mem
  have valid := mapped _ _ points parsed p mem
  by_cases w : p.size = 134
  · cases a : unpack (p.extract 0 67) <;> cases b : unpack (p.extract 67 134) <;>
      simp [readable,w,a,b,guard] at valid ⊢
  simp [w,guard] at valid

-- Remove the local slot, register every peer in order, then restore
-- the local pair at its original position.
theorem registration (sp : Profile) (t : Secrets) (d : Nat) (m : Bytes)
    (pairs : List Bytes) (z : Bytes)
    (ok : attempt sp (some t) d m pairs = (none,some z)) :
    let peers := pairs.take t.position ++ pairs.drop (t.position+1)
    peers.foldlM (register t) [] = some peers ∧
      assemble t.group.keys.length t.position t.pair peers = some pairs := by
  have response := congrArg Prod.snd ok
  change share sp t d m pairs = some z at response
  unfold share at response
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp response
  obtain ⟨_,slot,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,parsed,_⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨len,unique,valid⟩ := prepared _ _ _ _ r parsed
  have loc : pairs[t.position]? = some t.pair := by
    unfold guard at slot
    split at slot
    · assumption
    contradiction
  obtain ⟨hi,own⟩ := List.getElem?_eq_some_iff.mp loc
  let left := pairs.take t.position
  let right := pairs.drop (t.position+1)
  have split : left ++ t.pair :: right = pairs := by
    unfold left right
    rw [← own,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have order : pairs.Perm (t.pair :: (left ++ right)) :=
    split ▸ List.perm_middle
  have size := order.length_eq
  rw [List.length_cons] at size
  constructor
  · exact admit_peers t (left ++ right) (by omega) (order.nodup_iff.mp unique)
      (fun p h => valid p (order.mem_iff.mpr (List.mem_cons_of_mem _ h)))
  have nleft : left.length = t.position := by simp [left,Nat.min_eq_left hi.le]
  change assemble _ _ _ (left ++ right) = _
  rw [assemble,ite_eq_left (by omega)]
  rw [← nleft,List.take_left,List.drop_left]
  simpa using split

theorem register_rejected (t : Secrets) (peers : List Bytes) (p : Bytes) :
    register t peers p = none ↔ t.group.keys.length ≤ peers.length + 1 ∨
      p = t.pair ∨ p ∈ peers ∨ ¬ readable p := by
  by_cases room : peers.length + 1 < t.group.keys.length
  · by_cases fresh : p.size = 134 ∧ p ≠ t.pair ∧ p ∉ peers
    · obtain ⟨w,other,unused⟩ := fresh
      cases a : unpack (p.extract 0 67) <;> cases b : unpack (p.extract 67 134) <;>
        simp [register,readable,guard,room,w,other,unused,a,b,Nat.not_le_of_lt room]
    simp [register,readable,guard,room,fresh]
    grind
  simp [register,guard,room,Nat.le_of_not_lt room]

-- The successful session trace fixes both the public pair and the
-- local response. Replay registration from the same draft secrets.
theorem registered_session (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (m pair localBytes : Bytes) (pairs shares : List Bytes)
    (signature : Bytes)
    (trace : sessionTrace sp g i sk fresh bound m pair localBytes pairs shares signature) :
    let peers := pairs.take i ++ pairs.drop (i+1)
    ∃ t, start sp g i (num sk) bound fresh = some t ∧ t.pair = pair ∧
      peers.foldlM (register t) [] = some peers ∧
      assemble g.keys.length i pair peers = some pairs ∧
      attempt sp (some t) (num sk) m pairs = (none,some localBytes) ∧
      combine sp g m pairs shares = some signature ∧ verify sp g.pk m signature = true := by
  obtain ⟨_,⟨t,init,own,signed⟩,_,_,final⟩ := session_exact _ _ _ _ _ _ _ _ _ _ _ _ trace
  have same : t.position = i ∧ t.group = g := by
    unfold start at init
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp init
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
    rw [← Option.some.inj out]
    exact ⟨rfl,rfl⟩
  have replay := registration _ _ _ _ _ _ signed
  rw [same.1,same.2,own] at replay
  exact ⟨t,init,own,replay.1,replay.2,signed,final⟩

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.registration, ``P521.Spec.Triple.register_rejected,
      ``P521.Spec.Triple.registered_session] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
