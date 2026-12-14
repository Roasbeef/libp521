import AggregateCheck
import RoundModel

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

def keySum (xs : List Participant) :=
  sumPoints xs fun s => s.key.scanDigits s.weight 130

theorem key_sum_correct (xs : List Participant)
    (keys : ∀ s ∈ xs, represents s.key.coords s.q)
    (small : ∀ s ∈ xs, s.weight < n) :
    represents (keySum xs).coords (xs.map fun s => s.weight • s.q).sum :=
  sum_points_correct xs _ _ fun s hs =>
    mul_correct _ (keys s hs) _ (lt_trans (small s hs) (by decide))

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

-- Recover both coordinates of the aggregate key using the original weights.
theorem aggregate_key (xs : List Participant)
    (keys : ∀ s ∈ xs, represents s.key.coords s.q)
    (small : ∀ s ∈ xs, s.weight < n) :
    let q := keySum xs
    q.z ≠ 0 →
    ∃ x y : K, ∃ h : curve.Nonsingular x y, (xs.map fun s => s.weight • s.q).sum =
      .some x y h ∧ q.x*q.z^(p-2)%p = x.val ∧ q.y*q.z^(p-2)%p = y.val :=
  finite_coords _ _ (key_sum_correct xs keys small) (sum_reduced _ _)

-- Recover each packed column supplied to the binding hash.
private theorem packed_sum (xs : List Participant) (term : Participant → Triple)
    (value : Participant → curve.Point)
    (rep : represents (sumPoints xs term).coords (xs.map value).sum)
    (bs : Bytes) (enc : packedBytes (sumPoints xs term) bs) :
    ∃ x y : K, ∃ h : curve.Nonsingular x y, (xs.map value).sum = .some x y h ∧
      bs = pack ⟨x.val,y.val,1⟩ := by
  obtain ⟨x,y,h,eq,hx,hy⟩ := finite_coords _ _ rep (sum_reduced _ _) enc.1
  exact ⟨x,y,h,eq,by rw [enc.2,hx,hy]⟩

theorem round_accepted (sp : Profile) (m : Bytes) (xs : List Participant)
    (small : ∀ s ∈ xs, s.weight < n) (aa cc : Bytes) :
    let q := keySum xs
    let pk := pack ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩
    let a := sumPoints xs Participant.first
    let c := sumPoints xs Participant.second
    let b := hash sp "musig/binding" [aa,cc,pk,m]
    let r := a.sum (c.scanDigits b 130)
    let rx := pack ⟨r.x*r.z^(p-2)%p,r.y*r.z^(p-2)%p,1⟩
    let e := hash sp "schnorr/challenge" [rx,pk,m]
    q.z ≠ 0 → packedBytes a aa → packedBytes c cc → r.z ≠ 0 →
    (∀ s ∈ xs, s.checked b e) →
    (∃ x y : K, ∃ h : curve.Nonsingular x y, (xs.map Participant.u).sum = .some x y h ∧
      aa = pack ⟨x.val,y.val,1⟩) ∧
    (∃ x y : K, ∃ h : curve.Nonsingular x y, (xs.map Participant.v).sum = .some x y h ∧
      cc = pack ⟨x.val,y.val,1⟩) ∧
    accepts sp pk m rx (be 66 (xs.foldl (fun z s => (z+s.z)%n) 0)) := by
  intro q pk a c b r rx e finite first second live checked
  have bound : b < n := Nat.mod_lt _ prime_n.pos
  obtain ⟨x,y,hk,key,hx,hy⟩ := aggregate_key xs (fun s hs => (checked s hs).1) small finite
  have left : represents a.coords (xs.map Participant.u).sum :=
    sum_points_correct xs _ _ (fun s hs => (checked s hs).2.1)
  have right : represents c.coords (xs.map Participant.v).sum :=
    sum_points_correct xs _ _ (fun s hs => (checked s hs).2.2.1)
  have rep : represents r.coords ((xs.map Participant.u).sum + b • (xs.map Participant.v).sum) :=
    sum_correct _ _ left (mul_correct _ right b (lt_trans bound (by decide)))
  obtain ⟨u,v,hr,nonce,hu,hv⟩ := finite_coords r _ rep (Nat.mod_lt _ (by decide)) live
  have hpk : pk = pack ⟨x.val,y.val,1⟩ := by unfold pk; rw [hx,hy]
  have hrx : rx = pack ⟨u.val,v.val,1⟩ := by unfold rx; rw [hu,hv]
  refine ⟨packed_sum _ _ _ left aa first,packed_sum _ _ _ right cc second,?_⟩
  rw [hpk,hrx]
  apply combine_accepted sp m xs b bound x y u v hk hr key nonce
  rw [← hpk,← hrx]
  exact checked

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.aggregate_key, ``P521.Spec.Triple.round_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
