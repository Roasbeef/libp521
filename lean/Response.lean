import ScalarBytes
import PointBridge
import SignTrace

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000

open WeierstrassCurve.Affine

theorem even_correct (d a : Nat) (pk : Bytes) (small : d < n) (nz : d ≠ 0)
    (enc : evenEncoding d a pk) :
    ∃ x y : K, ∃ h : curve.Nonsingular x y,
      a • generator = .some x y h ∧ y.val%2 = 0 ∧ pk = be 66 x.val := by
  obtain ⟨_,x,y,h,eq,res⟩ := publicKey_correct d small nz
  simp only [Prod.mk.injEq] at res
  unfold evenEncoding at enc
  dsimp only at enc
  rw [res.1,res.2] at enc
  rw [enc.1,normalize_key d _ small,eq]
  split
  · exact ⟨x,y,h,rfl,by assumption,enc.2⟩
  · rename_i odd
    have ny : y ≠ 0 := y_nonzero (.some x y h) (all_killed _)
    rw [Point.neg_some]
    refine ⟨x,curve.negY x y,(nonsingular_neg x y).mpr h,rfl,?_,enc.2⟩
    rw [neg_y,parity_flip y ny]
    omega

-- The verifier must accept the exact candidate constructed before
-- Go runs its self-check. This holds for any expansion profile.
theorem response_accepted (sp : Profile) (pk m r : Bytes) (d a k b : Nat)
    (hd : d < n) (dn : d ≠ 0) (hk : k < n) (kn : k ≠ 0)
    (key : evenEncoding d a pk) (nonce : evenEncoding k b r) :
    let e := hash sp "schnorr/challenge" [r,pk,m]
    accepts sp pk m r (be 66 (response b e a)) := by
  intro e
  obtain ⟨x,y,h,q,even,hpk⟩ := even_correct _ _ _ hd dn key
  obtain ⟨u,v,j,t,parity,hr⟩ := even_correct _ _ _ hk kn nonce
  have fits (z : K) : z.val < p := modulus_eq ▸ z.val_lt
  have decode (z : K) : num (be 66 z.val) = z.val :=
    num_be _ _ (lt_trans (fits z) (by decide))
  have small : response b e a < n := Nat.mod_lt _ (by decide)
  have hx : num pk = x.val := hpk ▸ decode x
  have hu : num r = u.val := hr ▸ decode u
  apply (accepts_correct sp pk m r (be 66 (response b e a))).mpr
  rw [num_be _ _ (lt_trans small (by decide)),hx,hu,ZMod.natCast_zmod_val]
  refine ⟨fits x,fits u,small,y,h,even,?_⟩
  rw [← q,schnorr_response,t]
  exact ⟨parity,hr.symm⟩

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.be_num, ``P521.Spec.Triple.num_be, ``P521.Spec.Triple.even_correct,
      ``P521.Spec.Triple.response_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
