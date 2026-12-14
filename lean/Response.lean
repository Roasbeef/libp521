import ScalarBytes
import PointBridge
import SignTrace

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1500000

open WeierstrassCurve.Affine

theorem packed_correct (d : Nat) (pk : Bytes) (small : d < n) (nz : d ≠ 0)
    (enc : packedEncoding d pk) :
    ∃ x y : K, ∃ h : curve.Nonsingular x y,
      d • generator = .some x y h ∧ pk = pack ⟨x.val,y.val,1⟩ := by
  obtain ⟨_,x,y,h,eq,res⟩ := publicKey_correct d small nz
  simp only [Prod.mk.injEq] at res
  unfold packedEncoding at enc
  dsimp only at enc
  rw [res.1,res.2] at enc
  exact ⟨x,y,h,eq,enc⟩

theorem packed_parts (x y : K) :
    let a := num (pack ⟨x.val,y.val,1⟩)
    a % 2^527 = x.val ∧ a / 2^527 = y.val % 2 := by
  have hx : x.val < p := modulus_eq ▸ x.val_lt
  have small : x.val < 2^527 := lt_trans hx (by decide)
  have bound : x.val + y.val%2 * 2^527 < 256^66 := by omega
  simp only [pack,num_be _ _ bound]
  omega

theorem accepts_of_eq (sp : Profile) (m : Bytes) (s : Nat) (hs : s < n)
    (x y u v : K) (hk : curve.Nonsingular x y) (hr : curve.Nonsingular u v)
    (eq : s • generator - hash sp "schnorr/challenge"
      [pack ⟨u.val,v.val,1⟩,pack ⟨x.val,y.val,1⟩,m] •
      (Point.some x y hk : curve.Point) = .some u v hr) :
    accepts sp (pack ⟨x.val,y.val,1⟩) m (pack ⟨u.val,v.val,1⟩) (be 66 s) := by
  apply (accepts_correct _ _ _ _ _).mpr
  rw [num_be _ _ (lt_trans hs (by decide)),(packed_parts x y).1,
    (packed_parts x y).2,ZMod.natCast_zmod_val]
  refine ⟨modulus_eq ▸ x.val_lt,hs,y,hk,rfl,?_⟩
  rw [eq]

-- The verifier accepts the exact candidate constructed before the self-check.
theorem response_accepted (sp : Profile) (pk m r : Bytes) (d k : Nat)
    (hd : d < n) (dn : d ≠ 0) (hk : k < n) (kn : k ≠ 0)
    (key : packedEncoding d pk) (nonce : packedEncoding k r) :
    let e := hash sp "schnorr/challenge" [r,pk,m]
    accepts sp pk m r (be 66 (response k e d)) := by
  obtain ⟨x,y,h,q,rfl⟩ := packed_correct _ _ hd dn key
  obtain ⟨u,v,j,t,rfl⟩ := packed_correct _ _ hk kn nonce
  apply accepts_of_eq _ _ _ (Nat.mod_lt _ prime_n.pos) x y u v h j
  rw [← q]
  exact (schnorr_response k _ d).trans t

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.be_num, ``P521.Spec.Triple.num_be, ``P521.Spec.Triple.packed_correct,
      ``P521.Spec.Triple.accepts_of_eq,
      ``P521.Spec.Triple.response_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
