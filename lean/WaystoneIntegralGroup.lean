import WaystoneField
import WaystoneGroupProof

/-! Interpret the affine formulas over the integers with the same field
    operations as the Rocq verifier. Each finite result has canonical
    coordinates, so the projection preserves literal point equality. -/
namespace P521.Waystone.Integral
open Spec

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

abbrev Raw := Option (ℤ × ℤ)

def project : Group.Raw → Raw
  | none => none
  | some (x,y) => some (x.val,y.val)

def aff (x y : ℤ) : Raw := some (x % p,y % p)

def view (inf : Raw) (finite : ℤ → ℤ → Raw) : Raw → Raw
  | none => inf
  | some (x,y) => finite x y

def ifEq (x y : ℤ) (yes no : Raw) : Raw := if x % p = y % p then yes else no

def add := WaystoneGroup.add (Nat.cast : Nat → ℤ) (· - ·) (· * ·)
  Field.fdiv none aff view ifEq

def iter (f : Raw → Raw) (z : Raw) (n : Nat) := Nat.rec (motive := fun _ => Raw) z
  (fun _ a => f a) n

def scale := WaystoneGroup.scale (Nat.cast : Nat → ℤ) (· - ·) (· * ·)
  Field.fdiv none aff view ifEq iter

def base : Raw :=
  some (Int.ofNat (WaystoneWire.gx id Nat.add Nat.mul),
        Int.ofNat (WaystoneWire.gy id Nat.add Nat.mul))

theorem project_base : project Group.base = base := by
  unfold Group.base base
  rw [project,ZMod.val_natCast,ZMod.val_natCast,
      Nat.mod_eq_of_lt (show WaystoneWire.gx id Nat.add Nat.mul < modulus by decide +kernel),
      Nat.mod_eq_of_lt (show WaystoneWire.gy id Nat.add Nat.mul < modulus by decide +kernel)]
  rfl

theorem project_injective : Function.Injective project := by
  rintro (_|⟨x,y⟩) (_|⟨u,v⟩)
  · intro; rfl
  · intro h; cases h
  · intro h; cases h
  simp only [project,Option.some.injEq,Prod.mk.injEq,Int.natCast_inj,
    (ZMod.val_injective modulus).eq_iff,imp_self]

private theorem aff_eq (x y : ℤ) :
    aff x y = project (Group.aff (x : K) (y : K)) := by
  simp only [aff,Group.aff,project,Field.residue]

private theorem branch_eq (x y : ℤ) (a b : Group.Raw) :
    ifEq x y (project a) (project b) =
      project (Group.ifEq (x : K) (y : K) a b) := by
  simp only [ifEq,Group.ifEq,Field.cast_eq,apply_ite project]

theorem project_add (a b : Group.Raw) :
    project (Group.add a b) = add (project a) (project b) := by
  rcases a with _|⟨x,y⟩
  · rfl
  rcases b with _|⟨u,v⟩
  · rfl
  have inf : (none : Raw) = project none := rfl
  conv =>
    rhs
    simp only [project]
  simp only [Group.add,add,WaystoneGroup.add,Group.view,view,WaystoneGroup.tangent]
  simp only [aff_eq,inf,branch_eq,Field.cast_sub,Field.cast_mul,Field.cast_fdiv,
    Field.cast_lit,ZMod.natCast_zmod_val]

theorem project_scale (n : Nat) (a : Group.Raw) :
    project (Group.scale n a) = scale n (project a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change project (Group.add a (Group.scale n a)) = add (project a) (scale n (project a))
    rw [project_add,ih]

end P521.Waystone.Integral

open Lean Elab Command in
run_cmd do
  for name in [``P521.Waystone.Integral.project_base, ``P521.Waystone.Integral.project_injective,
      ``P521.Waystone.Integral.project_add, ``P521.Waystone.Integral.project_scale] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([ ``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
