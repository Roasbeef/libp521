import RowModel
import Response
import Batch

namespace P521.Spec.Batch
open WeierstrassCurve.Affine

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2048

-- A packed coordinate fixes the point before weighting.
def packedPoint (bs : Bytes) (q : curve.Point) :=
  ∃ x y : K, ∃ h : curve.Nonsingular x y,
    q = .some x y h ∧ num bs % 2^527 = x.val ∧ y.val%2 = num bs / 2^527

theorem packed_unique {bs : Bytes} {q t : curve.Point}
    (a : packedPoint bs q) (b : packedPoint bs t) : q = t := by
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

theorem packed_bytes {bs : Bytes} {x y : K} (width : bs.size = 66)
    (hx : num bs % 2^527 = x.val) (hy : y.val%2 = num bs / 2^527) :
    pack ⟨x.val,y.val,1⟩ = bs := by
  have eq : x.val + y.val%2 * 2^527 = num bs := by omega
  simp only [pack,eq,← width,Triple.be_num]

theorem row_iff (sp : Profile) (pk m r s : Bytes) (width : r.size = 66)
    (row : Item) (key : packedPoint pk row.key) (nonce : packedPoint r row.nonce)
    (z : row.response = num s) (small : row.response < n)
    (e : row.challenge = hash sp "schnorr/challenge" [r,pk,m]) :
    Triple.accepts sp pk m r s ↔ valid row := by
  have fits (x : K) : x.val < p := modulus_eq ▸ x.val_lt
  constructor
  · intro acceptance
    obtain ⟨hx,_,y,h,parity,matchR⟩ := (Triple.accepts_correct sp pk m r s).mp acceptance
    have canon : num pk % 2^527 = ((num pk % 2^527 : Nat) : K).val := by
      rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt hx]
    have hk := packed_unique key (q := row.key) (t := .some _ _ h)
      ⟨_,y,h,rfl,canon,parity⟩
    rw [← hk,← z,← e] at matchR
    rw [valid,← sub_eq_iff_eq_add]
    apply Eq.symm
    apply packed_unique nonce
    cases eq : row.response • generator - row.challenge • row.key with
    | zero => rw [eq] at matchR; exact False.elim matchR
    | some u v j =>
      rw [eq] at matchR
      rw [← matchR]
      exact ⟨u,v,j,rfl,(Triple.packed_parts u v).1,(Triple.packed_parts u v).2.symm⟩
  · intro good
    obtain ⟨x,y,h,hk,hx,hy⟩ := key
    obtain ⟨u,v,j,hr,hu,hv⟩ := nonce
    apply (Triple.accepts_correct sp pk m r s).mpr
    rw [hx,← z,← e,ZMod.natCast_zmod_val]
    refine ⟨fits x,small,y,h,hy,?_⟩
    rw [← hk,sub_eq_iff_eq_add.mpr good,hr]
    change pack ⟨u.val,v.val,1⟩ = r
    exact packed_bytes width hu hv

-- Successful single verification implies both lifts used by batch
-- preparation exist. A rejected preparation cannot hide a valid row.
theorem acceptance_requires_points (sp : Profile) (pk m r s : Bytes)
    (accepted : Triple.accepts sp pk m r s) :
    num s < n ∧ (∃ q, packedPoint pk q) ∧ (∃ t, packedPoint r t) := by
  obtain ⟨hx,hs,y,h,parity,matchR⟩ := (Triple.accepts_correct sp pk m r s).mp accepted
  have canon : num pk % 2^527 = ((num pk % 2^527 : Nat) : K).val := by
    rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt hx]
  refine ⟨hs,⟨.some _ _ h,_,y,h,rfl,canon,parity⟩,?_⟩
  split at matchR
  · exact False.elim matchR
  rename_i u v j _
  rw [← matchR]
  exact ⟨.some u v j,u,v,j,rfl,(Triple.packed_parts u v).1,(Triple.packed_parts u v).2.symm⟩

theorem liftable_iff (bs : Bytes) : liftable bs ↔ ∃ q, packedPoint bs q := by
  have lift := (Triple.lift_correct (num bs % 2^527) (num bs / 2^527)).1
  unfold liftable
  dsimp only
  simp only [lift]
  constructor
  · rintro ⟨y,hx,h,parity⟩
    refine ⟨.some _ _ h,_,y,h,rfl,?_,parity⟩
    rw [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt hx]
  rintro ⟨_,x,y,h,rfl,hx,parity⟩
  rw [hx,ZMod.natCast_zmod_val]
  exact ⟨y,modulus_eq ▸ x.val_lt,h,parity⟩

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
