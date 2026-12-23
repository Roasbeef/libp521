import WaystoneGroup
import WaystoneWire
import Complete

/-! Forget the curve proof on a mathlib point. The shared formulas
    preserve this projection through every addition and scalar action. -/
namespace P521.Waystone.Group
open Spec WeierstrassCurve.Affine
open Projective (result)

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

abbrev Raw := Option (K × K)

def raw : curve.Point → Raw
  | .zero => none
  | .some x y _ => some (x,y)

def aff (x y : K) : Raw := some (x,y)

def view (inf : Raw) (finite : K → K → Raw) : Raw → Raw
  | none => inf
  | some (x,y) => finite x y

def ifEq (x y : K) (yes no : Raw) : Raw := if x = y then yes else no

def add := WaystoneGroup.add (Nat.cast : Nat → K) (· - ·) (· * ·) (· / ·)
  none aff view ifEq

def iter (f : Raw → Raw) (z : Raw) (n : Nat) :=
  Nat.rec (motive := fun _ => Raw) z (fun _ a => f a) n

def scale := WaystoneGroup.scale (Nat.cast : Nat → K) (· - ·) (· * ·) (· / ·)
  none aff view ifEq iter

def base : Raw :=
  some (Nat.cast (WaystoneWire.gx id Nat.add Nat.mul),
        Nat.cast (WaystoneWire.gy id Nat.add Nat.mul))

theorem raw_generator : raw generator = base := by
  change some ((G.x : K), (G.y : K)) = base
  rw [show G.x = WaystoneWire.gx id Nat.add Nat.mul by decide +kernel,
      show G.y = WaystoneWire.gy id Nat.add Nat.mul by decide +kernel]
  rfl

theorem raw_injective : Function.Injective raw := by
  intro p q
  cases p <;> cases q <;> simp [raw]

private theorem raw_result {p : curve.Point} {x y u m : K}
    (h : xyz p = result x y u m) :
    raw p = aff (m^2-x-u) (m*(x-(m^2-x-u))-y) := by
  cases p with
  | zero => exact absurd (congrArg Projective.XYZ.z h) zero_ne_one
  | some a b ha =>
    have hx : a = m^2-x-u := congrArg Projective.XYZ.x h
    have hy : b = m*(x-(m^2-x-u))-y := congrArg Projective.XYZ.y h
    rw [raw,hx,hy]
    rfl

theorem raw_add (p q : curve.Point) : raw (p + q) = add (raw p) (raw q) := by
  cases p with
  | zero =>
    rw [← Point.zero_def,zero_add]
    rfl
  | some x y h =>
    cases q with
    | zero =>
      rw [← Point.zero_def,add_zero]
      rfl
    | some u v j =>
      conv =>
        rhs
        simp only [raw,add,WaystoneGroup.add,view,ifEq]
      by_cases hx : x = u
      · subst u
        rw [ite_eq_left rfl]
        by_cases hy : y = v
        · subst v
          rw [ite_eq_left rfl]
          simp only [WaystoneGroup.tangent,ifEq,Nat.cast_zero,Nat.cast_ofNat]
          by_cases hz : y = 0
          · rw [ite_eq_left hz,Point.add_self_of_Y_eq (by rw [neg_y,hz,neg_zero])]
            rfl
          rw [ite_eq_right hz]
          have ne : y ≠ -y := by
            intro e
            apply mul_ne_zero (show (2 : K) ≠ 0 by decide) hz
            rw [two_mul]
            exact eq_neg_iff_add_eq_zero.mp e
          rw [raw_result (double_coordinates h ne)]
          simp only [sq,two_mul,sub_add_eq_sub_sub]
        · have eq := (cubic h).trans (cubic j).symm
          have hv := (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_left hy
          rw [ite_eq_right hy,Point.add_of_Y_eq rfl (by rw [neg_y]; exact hv)]
          rfl
      · rw [ite_eq_right hx,raw_result (secant_coordinates h j hx)]
        have slope : (y-v)/(x-u) = (v-y)/(u-x) := by
          rw [← neg_sub v y,← neg_sub u x,neg_div_neg_eq]
        simp only [slope,sq]

theorem raw_scale (n : Nat) (p : curve.Point) : raw (n • p) = scale n (raw p) := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    rfl
  | succ n ih =>
    rw [succ_nsmul,add_comm,raw_add,ih]
    rfl

end
end P521.Waystone.Group

open Lean Elab Command in
run_cmd do
  for name in [``P521.Waystone.Group.raw_generator, ``P521.Waystone.Group.raw_injective,
      ``P521.Waystone.Group.raw_add, ``P521.Waystone.Group.raw_scale] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([ ``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
