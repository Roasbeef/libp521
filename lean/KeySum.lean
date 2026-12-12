import AggregateCheck
import HDPoint

namespace P521.Spec.Triple
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

-- The weighted key sum and both nonce columns use the same ordering.
-- No intermediate sum needs to be finite.
def sumPoints (xs : List Participant) (term : Participant → Triple) :=
  xs.foldl (fun q s => q.sum (term s)) (⟨0,1,0⟩ : Triple)

theorem sum_points_correct (xs : List Participant) (term : Participant → Triple)
    (value : Participant → curve.Point)
    (valid : ∀ s ∈ xs, represents (term s).coords (value s)) :
    represents (sumPoints xs term).coords (xs.map value).sum := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨1,one_ne_zero,?_⟩
    simp [sumPoints,coords,Projective.scale,xyz]
  | append_singleton xs s ih =>
    have prev := ih (fun t ht => valid t (by simp [ht]))
    simp only [sumPoints,List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,
      List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact sum_correct _ _ prev (valid s (by simp))

def keySum (xs : List Participant) (raw : Participant → Nat) :=
  sumPoints xs fun s => s.key.scanDigits (raw s) 130

theorem key_sum_correct (xs : List Participant) (raw : Participant → Nat)
    (keys : ∀ s ∈ xs, represents s.key.coords s.q)
    (small : ∀ s ∈ xs, raw s < n) :
    represents (keySum xs raw).coords (xs.map fun s => raw s • s.q).sum :=
  sum_points_correct xs _ _ fun s hs =>
    mul_correct _ (keys s hs) _ (lt_trans (small s hs) (by decide))

-- A negative aggregate sign negates every contribution. This holds
-- for every curve point because the cofactor is one.
private theorem sign_weight (q : curve.Point) (a parity : Nat) (small : a < n) :
    signed a parity • q = if parity%2 = 0 then a • q else -(a • q) := by
  unfold signed
  split
  · rfl
  rw [reduce_action q (all_killed q)]
  apply eq_neg_of_add_eq_zero_left
  rw [← add_smul,Nat.sub_add_cancel small.le]
  exact all_killed q

theorem sign_sum (xs : List Participant) (raw : Participant → Nat) (parity : Nat)
    (small : ∀ s ∈ xs, raw s < n)
    (adjust : ∀ s ∈ xs, s.weight = signed (raw s) parity) :
    (xs.map fun s => s.weight • s.q).sum =
      if parity%2 = 0 then (xs.map fun s => raw s • s.q).sum
      else -(xs.map fun s => raw s • s.q).sum := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [adjust s (by simp),sign_weight _ _ _ (small s (by simp)),
      ih (fun t ht => small t (by simp [ht])) (fun t ht => adjust t (by simp [ht]))]
    split <;> abel

private theorem sum_reduced (xs : List Participant) (term : Participant → Triple) :
    (sumPoints xs term).z < p := by
  induction xs using List.reverseRecOn with
  | nil => exact (by decide : 0 < p)
  | append_singleton xs s _ =>
    rw [sumPoints,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact Nat.mod_lt _ (by decide)

theorem finite_coords (a : Triple) (q : curve.Point) (rep : represents a.coords q)
    (small : a.z < p) (nonzero : a.z ≠ 0) :
    ∃ x y : K, ∃ h : curve.Nonsingular x y, q = .some x y h ∧
      a.x*a.z^(p-2)%p = x.val ∧ a.y*a.z^(p-2)%p = y.val := by
  cases q with
  | zero =>
    have hz : (a.z : K) = 0 := (infinity_test rep).mpr rfl
    apply False.elim
    apply nonzero
    simpa only [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt small,ZMod.val_zero]
      using congrArg ZMod.val hz
  | some x y h =>
    refine ⟨x,y,h,rfl,?_⟩
    exact Prod.mk.inj (affine_residues a.x a.y a.z rep)

-- The serialized x coordinate stays fixed under the parity adjustment.
theorem aggregate_key (xs : List Participant) (raw : Participant → Nat)
    (keys : ∀ s ∈ xs, represents s.key.coords s.q)
    (small : ∀ s ∈ xs, raw s < n) :
    let q := keySum xs raw
    q.z ≠ 0 →
    (∀ s ∈ xs, s.weight = signed (raw s) (q.y*q.z^(p-2)%p)) →
    ∃ x y : K, ∃ h : curve.Nonsingular x y, (xs.map fun s => s.weight • s.q).sum =
      .some x y h ∧ y.val%2 = 0 ∧ q.x*q.z^(p-2)%p = x.val := by
  intro q finite adjust
  obtain ⟨x,y,h,eq,hx,hy⟩ := finite_coords q _ (key_sum_correct xs raw keys small)
    (sum_reduced _ _) finite
  rw [sign_sum xs raw _ small adjust,eq,hy]
  split
  · exact ⟨x,y,h,rfl,by assumption,hx⟩
  · rename_i odd
    have ny : y ≠ 0 := y_nonzero (.some x y h) (all_killed _)
    rw [Point.neg_some]
    refine ⟨x,curve.negY x y,(nonsingular_neg x y).mpr h,rfl,?_,hx⟩
    rw [neg_y,parity_flip y ny]
    omega

-- Derive both aggregate points from the participant list. The
-- binding hash uses the compressed sums before any nonce negation.
theorem round_accepted (sp : Profile) (m : Bytes) (xs : List Participant)
    (raw : Participant → Nat) (small : ∀ s ∈ xs, raw s < n) (aa cc : Bytes) :
    let q := keySum xs raw
    let pk := be 66 (q.x*q.z^(p-2)%p)
    let a := sumPoints xs Participant.first
    let c := sumPoints xs Participant.second
    let b := hash sp "musig/binding" [aa,cc,pk,m]
    let r := a.sum (c.scanDigits b 130)
    let rx := be 66 (r.x*r.z^(p-2)%p)
    let e := hash sp "schnorr/challenge" [rx,pk,m]
    q.z ≠ 0 → compressedBytes a = some aa → compressedBytes c = some cc → r.z ≠ 0 →
    (∀ s ∈ xs, s.weight = signed (raw s) (q.y*q.z^(p-2)%p)) →
    (∀ s ∈ xs, s.checked b e (r.y*r.z^(p-2)%p%2)) →
    pointBytes (xs.map Participant.u).sum = some aa ∧
    pointBytes (xs.map Participant.v).sum = some cc ∧
    accepts sp pk m rx (be 66 (xs.foldl (fun z s => (z+s.z)%n) 0)) := by
  intro q pk a c b r rx e finite first second live adjust checked
  have bound : b < n := Nat.mod_lt _ prime_n.pos
  obtain ⟨x,y,hk,key,even,hx⟩ := aggregate_key xs raw
    (fun s hs => (checked s hs).1) small finite adjust
  have left : represents a.coords (xs.map Participant.u).sum :=
    sum_points_correct xs _ _ (fun s hs => (checked s hs).2.1)
  have right : represents c.coords (xs.map Participant.v).sum :=
    sum_points_correct xs _ _ (fun s hs => (checked s hs).2.2.1)
  have rep : represents r.coords ((xs.map Participant.u).sum + b • (xs.map Participant.v).sum) :=
    sum_correct _ _ left (mul_correct _ right b (lt_trans bound (by decide)))
  obtain ⟨u,v,hr,nonce,hu,hv⟩ := finite_coords r _ rep (Nat.mod_lt _ (by decide)) live
  have hpk : pk = be 66 x.val := congrArg (be 66) hx
  have hrx : rx = be 66 u.val := congrArg (be 66) hu
  refine ⟨(compressed_correct _ _ (sum_reduced _ _) left).symm.trans first,
    (compressed_correct _ _ (sum_reduced _ _) right).symm.trans second,?_⟩
  rw [hpk,hrx]
  apply combine_accepted sp m xs b bound x y u v hk hr key even nonce
  rw [← hpk,← hrx,← hv]
  exact checked

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.aggregate_key, ``P521.Spec.Triple.round_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
