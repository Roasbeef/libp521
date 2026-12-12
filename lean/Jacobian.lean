import HDBytes
import Drafts

namespace P521.Spec.J
open WeierstrassCurve.Affine Projective

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

-- The executable oracle stores X = x Z² and Y = y Z³.
-- Its infinity branch inspects the natural Z, so Z must be reduced.
def encodes (a : J) (q : curve.Point) :=
  a.z < p ∧ xyz q = if a.z = 0 then ⟨0,1,0⟩ else
    ⟨(a.x : K)/(a.z : K)^2,(a.y : K)/(a.z : K)^3,1⟩

private theorem cast_mod (x : Nat) : ((x%p : Nat) : K) = x := by
  rw [← modulus_eq,ZMod.natCast_mod]

private theorem cast_zero (x : Nat) (small : x < p) : (x : K) = 0 ↔ x = 0 := by
  constructor
  · intro eq
    simpa only [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt small,ZMod.val_zero]
      using congrArg ZMod.val eq
  · rintro rfl; rfl

private theorem cast_minus (x y : Nat) : ((Spec.sub x y : Nat) : K) = (x : K)-y := by
  have lt := Nat.mod_lt y (by decide : 0 < p)
  rw [Spec.sub,cast_mod,Nat.cast_sub (by omega),Nat.cast_add,cast_mod,
    ← modulus_eq,ZMod.natCast_self,add_zero]

private theorem finite {a : J} {x y : K} {h : curve.Nonsingular x y}
    (rep : a.encodes (.some x y h)) :
    (a.z : K) ≠ 0 ∧ (a.x : K) = x*(a.z : K)^2 ∧ (a.y : K) = y*(a.z : K)^3 := by
  obtain ⟨small,eq⟩ := rep
  split at eq
  · simp [xyz] at eq
  rename_i nz
  have ne := mt (cast_zero _ small).mp nz
  simp only [xyz,XYZ.mk.injEq] at eq
  exact ⟨ne,((eq_div_iff (pow_ne_zero _ ne)).mp eq.1).symm,
    ((eq_div_iff (pow_ne_zero _ ne)).mp eq.2.1).symm⟩

theorem double_correct (a : J) (q : curve.Point) (ha : a.encodes q) :
    (double a).encodes (q+q) := by
  have small : (double a).z < p := Nat.mod_lt _ (by decide)
  refine ⟨small,?_⟩
  cases q with
  | zero =>
    have hz : a.z = 0 := by
      have eq := ha.2
      split at eq
      · assumption
      simp [xyz] at eq
    have zero : (double a).z = 0 := by simp [double,hz]
    rw [ite_eq_left zero]
    rw [← Point.zero_def,zero_add]
    rfl
  | some x y h =>
    obtain ⟨nz,hx,hy⟩ := finite ha
    have ny : y ≠ 0 := y_nonzero _ (all_killed (.some x y h))
    have nonzero : (double a).z ≠ 0 := by
      rw [ne_eq,← cast_zero _ small]
      simp only [double,cast_mod,Nat.cast_mul,Nat.cast_ofNat,hy]
      exact mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero ny (pow_ne_zero _ nz))) nz
    rw [ite_eq_right nonzero,double_coordinates h (no_vertical_tangent h)]
    simp only [double,result,XYZ.mk.injEq,cast_minus,cast_mod,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,hx,hy]
    have two : (2 : K) ≠ 0 := by decide
    refine ⟨?_,?_,trivial⟩ <;> field_simp [two] <;> ring


-- Equal x coordinates mean either a doubling or a vertical line.
-- Only the first case calls double. The other produces Z = 0.
theorem mixed_finite (a b : J) (q : curve.Point) (ha : a.encodes q)
    (bz : b.z = 1) (g : curve.Nonsingular (b.x : K) (b.y : K)) :
    (mixed a b).encodes (q + Point.some _ _ g) := by
  have live : b.z ≠ 0 := by rw [bz]; decide
  cases q with
  | zero =>
    have hz : a.z = 0 := by
      have eq := ha.2
      split at eq
      · assumption
      simp [xyz] at eq
    rw [mixed,ite_eq_right live,ite_eq_left hz,← Point.zero_def,zero_add]
    refine ⟨by rw [bz]; decide,?_⟩
    rw [ite_eq_right live]
    simp only [xyz,bz,Nat.cast_one,one_pow,div_one]
  | some x y h =>
    obtain ⟨nz,hx,hy⟩ := finite ha
    have nonzero : a.z ≠ 0 := mt (cast_zero _ ha.1).mpr nz
    let u := (b.x : K)
    let v := (b.y : K)
    let d := Spec.sub (b.x*a.z^2) a.x
    let t := Spec.sub (b.y*a.z^3) a.y
    have hd : (d : K) = (u-x)*(a.z : K)^2 := by
      unfold d u
      rw [cast_minus,Nat.cast_mul,Nat.cast_pow,hx,sub_mul]
    have ht : (t : K) = (v-y)*(a.z : K)^3 := by
      unfold t v
      rw [cast_minus,Nat.cast_mul,Nat.cast_pow,hy,sub_mul]
    have dx : d = 0 ↔ x = u := by
      rw [← cast_zero d (Nat.mod_lt _ (by decide)),hd,mul_eq_zero]
      simp [nz,sub_eq_zero,eq_comm]
    have ty : t = 0 ↔ y = v := by
      rw [← cast_zero t (Nat.mod_lt _ (by decide)),ht,mul_eq_zero]
      simp [nz,sub_eq_zero,eq_comm]
    rw [mixed,ite_eq_right live,ite_eq_right nonzero]
    dsimp only
    by_cases same : x = u ∧ y = v
    · rw [ite_eq_left (And.intro (dx.mpr same.1) (ty.mpr same.2))]
      have eq : Point.some _ _ h = Point.some _ _ g := by
        obtain ⟨rfl,rfl⟩ := same
        rfl
      rw [← eq]
      exact double_correct _ _ ha
    rw [ite_eq_right (fun z => same ⟨dx.mp z.1,ty.mp z.2⟩)]
    refine ⟨Nat.mod_lt _ (by decide),?_⟩
    by_cases eq : x = u
    · have opp : y = -v := by
        have sq : y^2 = v^2 := by rw [cubic h,cubic g,eq]
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left (fun e => same ⟨eq,e⟩)
      have vert : y = curve.negY u v := by rwa [neg_y]
      rw [Point.add_of_Y_eq eq vert]
      have zero : a.z*d%p = 0 := by rw [dx.mpr eq,mul_zero,Nat.zero_mod]
      rw [ite_eq_left zero]
      rfl
    have ne : u-x ≠ 0 := sub_ne_zero.mpr (Ne.symm eq)
    have live : a.z*d%p ≠ 0 := by
      rw [ne_eq,← cast_zero _ (Nat.mod_lt _ (by decide)),cast_mod,Nat.cast_mul,hd]
      exact mul_ne_zero nz (mul_ne_zero ne (pow_ne_zero _ nz))
    rw [ite_eq_right live,secant_coordinates h g eq]
    simp only [result,XYZ.mk.injEq,cast_minus,cast_mod,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
      Nat.cast_ofNat,hx,hy]
    have ne' := sub_ne_zero.mpr eq
    unfold u v at *
    refine ⟨?_,?_,trivial⟩ <;> field_simp <;> ring

theorem addG_correct (a : J) (q : curve.Point) (ha : a.encodes q) :
    (addG a).encodes (q+generator) := by
  have eq : mixed a G = addG a := by
    rw [mixed,ite_eq_right (by decide : G.z ≠ 0)]
    rfl
  rw [← eq,generator]
  exact mixed_finite a G q ha rfl generator_nonsingular

end P521.Spec.J

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.J.double_correct, ``P521.Spec.J.mixed_finite, ``P521.Spec.J.addG_correct] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
