import Response
import Batch

namespace P521.Spec.Batch
open WeierstrassCurve.Affine

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048

-- A prepared coordinate has a canonical representative and an even
-- ordinate. It identifies a unique point before any weighting.
def evenPoint (bs : Bytes) (q : curve.Point) :=
  ∃ x y : K, ∃ h : curve.Nonsingular x y,
    q = .some x y h ∧ num bs = x.val ∧ y.val%2 = 0

theorem even_unique {bs : Bytes} {q t : curve.Point}
    (a : evenPoint bs q) (b : evenPoint bs t) : q = t := by
  obtain ⟨x,y,h,rfl,hx,hy⟩ := a
  obtain ⟨u,v,j,rfl,hu,hv⟩ := b
  have eq : x = u := ZMod.val_injective _ (hx.symm.trans hu)
  subst u
  have one := lift_recovers h
  have two := lift_recovers j
  rw [hy] at one
  rw [hv] at two
  have same : y = v := one.symm.trans two
  cases same
  rfl

theorem row_iff (sp : Profile) (pk m r s : Bytes) (width : r.size = 66)
    (row : Item) (key : evenPoint pk row.key) (nonce : evenPoint r row.nonce)
    (z : row.response = num s) (small : row.response < n)
    (e : row.challenge = hash sp "schnorr/challenge" [r,pk,m]) :
    Triple.accepts sp pk m r s ↔ valid row := by
  have fits (x : K) : x.val < p := modulus_eq ▸ x.val_lt
  constructor
  · intro acceptance
    obtain ⟨hx,_,_,y,h,even,matchR⟩ := (Triple.accepts_correct sp pk m r s).mp acceptance
    have canon : num pk = ((num pk : Nat) : K).val := by
      rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt hx]
    have hk := even_unique key (q := row.key) (t := .some _ _ h)
      ⟨_,y,h,rfl,canon,even⟩
    rw [← hk,← z,← e] at matchR
    rw [valid,← sub_eq_iff_eq_add]
    apply Eq.symm
    apply even_unique nonce
    cases eq : row.response • generator - row.challenge • row.key with
    | zero => rw [eq] at matchR; exact False.elim matchR
    | some u v j =>
      rw [eq] at matchR
      obtain ⟨parity,enc⟩ := matchR
      refine ⟨u,v,j,rfl,?_,parity⟩
      rw [← enc,Triple.num_be _ _ (lt_trans (fits u) (by decide))]
  · intro good
    obtain ⟨x,y,h,hk,hx,hy⟩ := key
    obtain ⟨u,v,j,hr,hu,hv⟩ := nonce
    apply (Triple.accepts_correct sp pk m r s).mpr
    rw [hx,hu,← z,← e,ZMod.natCast_zmod_val]
    refine ⟨fits x,fits u,small,y,h,hy,?_⟩
    rw [← hk,sub_eq_iff_eq_add.mpr good,hr]
    refine ⟨hv,?_⟩
    rw [← hu,← width,Triple.be_num]

-- Successful single verification implies both lifts used by batch
-- preparation exist. A rejected preparation cannot hide a valid row.
theorem acceptance_requires_points (sp : Profile) (pk m r s : Bytes)
    (accepted : Triple.accepts sp pk m r s) :
    num s < n ∧ (∃ q, evenPoint pk q) ∧ (∃ t, evenPoint r t) := by
  obtain ⟨hx,_,hs,y,h,even,matchR⟩ := (Triple.accepts_correct sp pk m r s).mp accepted
  have canon : num pk = ((num pk : Nat) : K).val := by
    rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt hx]
  refine ⟨hs,⟨.some _ _ h,_,y,h,rfl,canon,even⟩,?_⟩
  split at matchR
  · exact False.elim matchR
  rename_i u v j _
  obtain ⟨parity,enc⟩ := matchR
  refine ⟨.some u v j,u,v,j,rfl,?_,parity⟩
  have small : u.val < p := modulus_eq ▸ u.val_lt
  rw [← enc,Triple.num_be _ _ (lt_trans small (by decide))]

def liftable (bs : Bytes) :=
  let x := num bs
  let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
  let y := rhs^(2^519)%p
  x < p ∧ y*y%p = rhs

theorem liftable_iff (bs : Bytes) : liftable bs ↔ ∃ q, evenPoint bs q := by
  have lift := (Triple.lift_correct (num bs) 0).1
  simp only [Nat.zero_le,true_and] at lift
  unfold liftable
  dsimp only
  rw [lift]
  constructor
  · rintro ⟨y,hx,h,even⟩
    refine ⟨.some _ _ h,_,y,h,rfl,?_,even⟩
    rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt hx]
  rintro ⟨_,x,y,h,rfl,hx,even⟩
  rw [hx,ZMod.natCast_zmod_val]
  exact ⟨y,modulus_eq ▸ x.val_lt,h,even⟩

theorem prepare_rejects (sp : Profile) (pk m r s : Bytes)
    (bad : ¬(num s < n ∧ liftable pk ∧ liftable r)) : ¬Triple.accepts sp pk m r s := by
  rw [liftable_iff,liftable_iff] at bad
  exact fun accepted => bad (acceptance_requires_points sp pk m r s accepted)

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.row_iff, ``P521.Spec.Batch.prepare_rejects] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
