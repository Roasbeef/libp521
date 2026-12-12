import DraftShare
import FinishExact

namespace P521.Spec

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

private theorem position {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (i : Nat) (x : α) (y : β) (ok : xs.mapM f = some ys)
    (input : xs[i]? = some x) (image : f x = some y) : ys[i]? = some y := by
  induction xs generalizing ys i with
  | nil => simp at input
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    cases h : f a with
    | none => simp [h] at ok
    | some b =>
      cases rest : xs.mapM f with
      | none => simp [h,rest] at ok
      | some tail =>
        simp [h,rest] at ok
        subst ys
        cases i with
        | zero =>
          simp at input
          subst a
          exact h.symm.trans image
        | succ j => exact ih tail j rest input

private theorem pair_at (sp : Profile) (g : Roster) (m : Bytes) (pairs : List Bytes)
    (r : Round) (i a c : Nat) (ha : 0 < a ∧ a < n) (hc : 0 < c ∧ c < n)
    (raw : pairs[i]? = some (compressed a ++ compressed c))
    (prepared : prepare sp g m pairs = some r) :
    r.pairs[i]? = some (base a,base c) ∧ r.binding < n := by
  unfold prepare at prepared
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp prepared
  obtain ⟨ps,parsed,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
  rw [← Option.some.inj out]
  refine ⟨position _ _ _ _ _ _ parsed raw ?_,Nat.mod_lt _ prime_n.pos⟩
  have la : (compressed a).size = 67 := by simp [compressed,be]
  have lc : (compressed c).size = 67 := by simp [compressed,be]
  have first : (compressed a ++ compressed c).extract 0 67 = compressed a := by
    rw [← la,Array.extract_append_left]
    simp
  have second : (compressed a ++ compressed c).extract 67 134 = compressed c := by
    rw [show 134 = (compressed a).size+(compressed c).size by omega,← la,Array.extract_append_right]
    simp
  simp [la,lc,first,second,guard,unpack_compressed a ha.2 ha.1.ne',unpack_compressed c hc.2 hc.1.ne']

private theorem accepted {p : Prop} [Decidable p] {x : Unit}
    (h : (guard p : Option Unit) = some x) : p := by
  by_contra bad
  simp [guard,bad] at h

private theorem started (sp : Profile) (g : Roster) (i d : Nat) (bound : Option Bytes)
    (fresh : Bytes) (t : Secrets) (ok : start sp g i d bound fresh = some t) :
    (0 < d ∧ d < n) ∧ g.keys[i]? = some (compressed d) ∧
    (0 < t.first ∧ t.first < n) ∧ (0 < t.second ∧ t.second < n) ∧
    t.pair = compressed t.first ++ compressed t.second ∧
    t.group = g ∧ t.message = bound ∧ t.position = i := by
  unfold start at ok
  obtain ⟨_,hd,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨k,key,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,eq,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,nonzero,value⟩ := Option.bind_eq_some_iff.mp rest
  have secret := accepted hd
  rw [← Option.some.inj value]
  have same := accepted eq
  subst k
  have pos := accepted nonzero
  refine ⟨⟨secret.1,secret.2.1⟩,key,⟨Nat.pos_of_ne_zero pos.1,?_⟩,
    ⟨Nat.pos_of_ne_zero pos.2,?_⟩,rfl,rfl,rfl,rfl⟩ <;>
    cases bound <;> exact Nat.mod_lt _ prime_n.pos

theorem attempt_exact (sp : Profile) (g : Roster) (i d : Nat) (bound : Option Bytes)
    (fresh m : Bytes) (t : Secrets) (pairs : List Bytes) (r : Round) (w : Nat)
    (ok : start sp g i d bound fresh = some t) (matchesMsg : bound = none ∨ bound = some m)
    (slot : pairs[i]? = some t.pair) (prepared : prepare sp g m pairs = some r)
    (weight : g.weights[i]? = some w) :
    let k := (t.first + r.binding*t.second)%n
    attempt sp (some t) d m pairs =
      (none,some (be 66 (response (signed k r.nonce.y) r.challenge (w*d)))) := by
  obtain ⟨hd,key,ha,hc,pair,group,msg,pos⟩ := started sp g i d bound fresh t ok
  have data := pair_at sp g m pairs r i t.first t.second ha hc (slot.trans (congrArg some pair)) prepared
  have check := local_response g r i d t.first t.second w hd ha.2 hc.2 key data.1 weight
  simp only [attempt,share,group,msg,pos,matchesMsg,slot,hd.1,hd.2,key,and_self,guard_true,
    Option.bind_eq_bind,Option.bind_some,prepared,weight,check]
  rfl

-- Use the Go callback's output directly. The binding bound follows
-- from preparation, and the sign bit is the final nonce's parity.
theorem attempt_finish (sp : Profile) (g : Roster) (i d : Nat) (bound : Option Bytes)
    (fresh m : Bytes) (t : Secrets) (pairs : List Bytes) (r : Round) (w : Nat)
    (ok : start sp g i d bound fresh = some t) (matchesMsg : bound = none ∨ bound = some m)
    (slot : pairs[i]? = some t.pair) (prepared : prepare sp g m pairs = some r)
    (weight : g.weights[i]? = some w) (out : Option Bytes)
    (trace : Triple.finishTrace d t.first t.second r.binding r.challenge w (r.nonce.y%2) out) :
    attempt sp (some t) d m pairs = (none,out) := by
  obtain ⟨hd,_,ha,hc,pair,_⟩ := started sp g i d bound fresh t ok
  have data := pair_at sp g m pairs r i t.first t.second ha hc (slot.trans (congrArg some pair)) prepared
  rw [attempt_exact sp g i d bound fresh m t pairs r w ok matchesMsg slot prepared weight,
    Triple.finish_exact _ _ _ _ _ _ _ _ hd.2 ha.2 hc.2 data.2 (by omega) trace]
  simp only [signed,Nat.mod_mod]

private theorem roster_lengths (sp : Profile) (keys : List Bytes) (g : Roster)
    (made : roster sp keys = some g) : g.weights.length = g.keys.length := by
  unfold roster at made
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp rest
  rw [← Option.some.inj result]
  simp

-- Once Start succeeds on a constructed roster, there is a weight
-- for this signer. The local check cannot introduce a new failure.
theorem attempt_success (sp : Profile) (keys : List Bytes) (g : Roster) (i d : Nat)
    (bound : Option Bytes) (fresh m : Bytes) (t : Secrets) (pairs : List Bytes)
    (made : roster sp keys = some g) (ok : start sp g i d bound fresh = some t) :
    (attempt sp (some t) d m pairs).2.isSome ↔
      (bound = none ∨ bound = some m) ∧ pairs[i]? = some t.pair ∧
      (prepare sp g m pairs).isSome := by
  obtain ⟨_,key,_,_,_,group,msg,pos⟩ := started sp g i d bound fresh t ok
  constructor
  · intro good
    obtain ⟨z,h⟩ := Option.isSome_iff_exists.mp good
    change share sp t d m pairs = some z at h
    unfold share at h
    simp only [pos,group,msg] at h
    obtain ⟨_,hm,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,slot,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨r,prep,_⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨accepted hm,accepted slot,Option.isSome_iff_exists.mpr ⟨r,prep⟩⟩
  · rintro ⟨matchesMsg,slot,valid⟩
    obtain ⟨r,prep⟩ := Option.isSome_iff_exists.mp valid
    have idx : i < g.weights.length := by
      rw [roster_lengths sp keys g made]
      exact List.getElem?_eq_some_iff.mp key |>.choose
    rw [attempt_exact sp g i d bound fresh m t pairs r g.weights[i] ok matchesMsg slot
      prep (List.getElem?_eq_getElem idx)]
    rfl

theorem assembled_success (sp : Profile) (keys : List Bytes) (g : Roster) (i d : Nat)
    (bound : Option Bytes) (fresh m : Bytes) (t : Secrets) (peers pairs : List Bytes)
    (made : roster sp keys = some g) (ok : start sp g i d bound fresh = some t)
    (full : assemble g.keys.length i t.pair peers = some pairs) :
    (attempt sp (some t) d m pairs).2.isSome ↔
      (bound = none ∨ bound = some m) ∧ (prepare sp g m pairs).isSome := by
  rw [attempt_success sp keys g i d bound fresh m t pairs made ok,
    and_iff_right (local_slot _ _ _ _ _ full)]

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.attempt_exact, ``P521.Spec.attempt_finish,
      ``P521.Spec.attempt_success, ``P521.Spec.assembled_success] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
