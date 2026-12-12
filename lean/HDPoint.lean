import Response

namespace P521.Spec.Triple
open P521.Projective WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000

-- A missing encoding is the failure flag returned at infinity.
def compressedBytes (a : Triple) : Option Bytes :=
  if a.z = 0 then none else
    some (#[UInt8.ofNat (2 + a.y*a.z^(p-2)%p%2)] ++ be 66 (a.x*a.z^(p-2)%p))

def pointBytes : curve.Point → Option Bytes
  | .zero => none
  | .some x y _ => some (#[UInt8.ofNat (2 + y.val%2)] ++ be 66 x.val)

theorem compressed_correct (a : Triple) (q : curve.Point) (hz : a.z < p)
    (h : represents a.coords q) : compressedBytes a = pointBytes q := by
  have inf : a.z = 0 ↔ q = 0 := by
    rw [← infinity_test h]
    change a.z = 0 ↔ (a.z : K) = 0
    constructor
    · intro zero
      rw [zero,Nat.cast_zero]
    · intro zero
      simpa only [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt hz,ZMod.val_zero]
        using congrArg ZMod.val zero
  have pair := affine_residues a.x a.y a.z h
  cases q with
  | zero => simp [compressedBytes,inf,Point.zero_def,pointBytes]
  | some x y j =>
    simp only [Prod.mk.injEq] at pair
    rw [compressedBytes,pair.1,pair.2]
    simp [inf,Point.zero_def,pointBytes]

-- The point operation also covers tweak zero and a cancelling tweak.
theorem public_child (a : Triple) (d t : Nat) (small : t < n)
    (h : represents a.coords (d • generator)) :
    compressedBytes (a.sum (accumulate t 105)) = pointBytes (((d+t)%n) • generator) := by
  rw [public_derivation]
  exact compressed_correct _ _ (Nat.mod_lt _ (by decide))
    (sum_correct _ _ h (mulBase_correct t (lt_trans small (by decide))))

theorem zero_child (d t : Nat) :
    pointBytes (((d+t)%n) • generator) = none ↔ (d+t)%n = 0 := by
  let k := (d+t)%n
  constructor
  · intro fail
    by_contra nz
    obtain ⟨_,x,y,h,eq,_⟩ := publicKey_correct k (Nat.mod_lt _ (by decide)) nz
    change pointBytes (k • generator) = none at fail
    rw [eq,pointBytes] at fail
    contradiction
  · intro zero
    rw [zero,zero_nsmul]
    rfl

-- Decoding the parent chooses the ordinate with the supplied parity.
-- The field width is large enough to recover every possible x.
theorem parent_lift (x y : K) (h : curve.Nonsingular x y) :
    let u := num (be 66 x.val)
    let bit := y.val%2
    let rhs := (((u*u%p + p - 3)%p*u)%p + coeffB)%p
    let root := rhs^(2^519)%p
    let a : Triple := ⟨u,if root%2 = bit then root else (p-root)%p,1⟩
    (u < p ∧ bit ≤ 1 ∧ root*root%p = rhs) ∧ represents a.coords (.some x y h) := by
  intro u bit rhs root a
  have small : x.val < p := modulus_eq ▸ x.val_lt
  have hu : u = x.val := num_be _ _ (lt_trans small (by decide))
  have cast : (u : K) = x := by rw [hu,ZMod.natCast_zmod_val]
  have hn : curve.Nonsingular u y := by rw [cast]; exact h
  have lift := lift_correct u bit
  dsimp only at lift
  constructor
  · exact lift.1.mpr ⟨y,hu ▸ small,hn,rfl⟩
  · have ordinate : a.y = y.val := by
      unfold a root rhs
      dsimp only
      exact lift.2 y hn rfl
    refine ⟨1,one_ne_zero,?_⟩
    simp only [coords,ordinate,xyz,scale,one_mul,ZMod.natCast_zmod_val]
    change (⟨(u : K),y,((1 : Nat) : K)⟩ : XYZ K) = _
    rw [Nat.cast_one,cast]

-- Start at the affine residues of the private parent. The normal
-- public path lifts those residues and adds the same tweak. Compare
-- the resulting bytes, including the missing encoding at infinity.
theorem child_agreement (d t : Nat) (hd : d < n) (nz : d ≠ 0) (ht : t < n) :
    let q := accumulate d 105
    let u := num (be 66 (q.x*q.z^(p-2)%p))
    let bit := q.y*q.z^(p-2)%p%2
    let rhs := (((u*u%p + p - 3)%p*u)%p + coeffB)%p
    let root := rhs^(2^519)%p
    let a : Triple := ⟨u,if root%2 = bit then root else (p-root)%p,1⟩
    let pub := compressedBytes (a.sum (accumulate t 105))
    (u < p ∧ bit ≤ 1 ∧ root*root%p = rhs) ∧
      pub = compressedBytes (accumulate ((d+t)%n) 105) ∧
      (pub = none ↔ (d+t)%n = 0) := by
  intro q
  obtain ⟨_,x,y,h,eq,res⟩ := publicKey_correct d hd nz
  change (q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p) = _ at res
  simp only [Prod.mk.injEq] at res
  rw [res.1,res.2]
  intro u bit rhs root a pub
  obtain ⟨valid,rep⟩ := parent_lift x y h
  have parent : represents a.coords (d • generator) := by rw [eq]; exact rep
  have result : pub = pointBytes (((d+t)%n) • generator) := public_child a d t ht parent
  have reduced : (accumulate ((d+t)%n) 105).z < p := by
    rw [accumulate]
    exact Nat.mod_lt _ (by decide)
  exact ⟨valid,result.trans (compressed_correct _ _ reduced
    (mulBase_correct _ (lt_trans (Nat.mod_lt _ (by decide : 0 < n)) (by decide)))).symm,
    result ▸ zero_child d t⟩

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.compressed_correct, ``P521.Spec.Triple.public_child,
      ``P521.Spec.Triple.zero_child, ``P521.Spec.Triple.parent_lift,
      ``P521.Spec.Triple.child_agreement] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
