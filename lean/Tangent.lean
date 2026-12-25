import FixedBase
import PointModel

namespace P521.Spec.Triple
open P521.Projective

def coords (a : Triple) : XYZ K := ⟨a.x,a.y,a.z⟩

end P521.Spec.Triple
set_option exponentiation.threshold 2048

namespace P521.Spec.Triple.Tangent
open P521.Projective WeierstrassCurve.Affine

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

noncomputable section

def encode (z : K) (a : XYZ K) : State K :=
  ⟨z^2*a.x, z^3*(2*a.y), z^4*(3*a.x^2-3), z⟩

private theorem start_encode (z x y : K) :
    start (· + ·) (· - ·) (· * ·) (z*x) (z*y) z = encode z ⟨x,y,1⟩ := by
  simp only [start, encode, State.mk.injEq]
  refine ⟨?_,?_,?_,trivial⟩ <;> ring

-- With m the old tangent slope, d is the change in affine x.
private theorem slope_update (x y m : K) (hm : m*(2*y) = 3*x^2-3) :
    let u := m^2-x-x
    let d := x-u
    d^2-m*(2*(m*d-y)) = 3*u^2-3 := by
  dsimp only
  linear_combination hm

private theorem step_encode (z x y m : K) (hm : m*(2*y) = 3*x^2-3) :
    step (· + ·) (· - ·) (· * ·) false (encode z ⟨x,y,1⟩) =
      encode (z^4*(2*y)) (result x y x m) := by
  have h := slope_update x y m hm
  dsimp only at h
  simp only [step, encode, result, State.mk.injEq, Bool.false_eq_true, ite_false]
  rw [← hm, ← h]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

private theorem last_encode (z x y m : K) (hm : m*(2*y) = 3*x^2-3) :
    finish (· + ·) (· * ·) XYZ.mk (step (· + ·) (· - ·) (· * ·) true (encode z ⟨x,y,1⟩)) =
      scale (2*(z^4*(2*y))^3) (result x y x m) := by
  simp only [finish, step, encode, result, scale, XYZ.mk.injEq, ite_true]
  rw [← hm]
  refine ⟨?_,?_,?_⟩ <;> ring

def invariant (s : State K) (q : curve.Point) : Prop :=
  q ≠ 0 ∧ ∃ z : K, z ≠ 0 ∧ s = encode z (xyz q)

private theorem advance {s : State K} {q : curve.Point} (h : invariant s q) :
    invariant (step (· + ·) (· - ·) (· * ·) false s) (2 • q) ∧
    represents (finish (· + ·) (· * ·) XYZ.mk (step (· + ·) (· - ·) (· * ·) true s)) (2 • q) := by
  obtain ⟨hq,z,hz,rfl⟩ := h
  cases q with
  | zero => exact absurd rfl hq
  | some x y hp =>
    have hn := no_vertical_tangent hp
    have hy : 2*y ≠ 0 := by rw [two_mul]; exact mt eq_neg_iff_add_eq_zero.mpr hn
    have hd := double_coordinates hp hn
    have finite : (Point.some x y hp : curve.Point) + .some x y hp ≠ 0 := by
      intro e
      rw [e] at hd
      exact zero_ne_one (congrArg XYZ.z hd)
    have hm := div_mul_cancel₀ (3*x^2-3) hy
    have nz := mul_ne_zero (pow_ne_zero 4 hz) hy
    rw [two_smul]
    refine ⟨⟨finite,_,nz,?_⟩,_,mul_ne_zero (by decide : (2 : K) ≠ 0) (pow_ne_zero 3 nz),?_⟩
    · rw [hd]
      exact step_encode z x y _ hm
    · rw [hd]
      exact last_encode z x y _ hm
end
end P521.Spec.Triple.Tangent

namespace P521.Spec.Triple
open P521.Projective WeierstrassCurve.Affine Tangent

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Tangent

def toField (s : State Nat) : State K := ⟨s.x,s.n,s.l,s.z⟩

private theorem cast_mod (x : Nat) : ((x%p : Nat) : K) = x := by
  rw [← modulus_eq,ZMod.natCast_mod]

private theorem cast_sub (x y : Nat) (hy : y < p) :
    ((minus x y : Nat) : K) = (x : K)-y := by
  rw [minus,cast_mod,Nat.cast_sub (by omega),Nat.cast_add,
    ← modulus_eq,ZMod.natCast_self,add_zero]

private theorem cast_start (a : Triple) :
    toField (start add minus mul a.x a.y a.z) =
      start (· + ·) (· - ·) (· * ·) a.coords.x a.coords.y a.coords.z := by
  simp (disch := apply Nat.mod_lt; decide) only [start,toField,coords,cast_sub,
    add,mul,cast_mod,Nat.cast_mul,Nat.cast_add]

private theorem cast_step (b : Bool) (s : State Nat) :
    toField (step add minus mul b s) =
      step (· + ·) (· - ·) (· * ·) b (toField s) := by
  cases b <;> simp (disch := (try unfold minus); apply Nat.mod_lt; decide) only
    [step,toField,cast_sub,add,mul,cast_mod,Nat.cast_mul,Nat.cast_add,
     Bool.false_eq_true,ite_false,ite_true]

private theorem cast_finish (s : State Nat) :
    coords (finish add mul Triple.mk s) = finish (· + ·) (· * ·) XYZ.mk (toField s) := by
  simp only [finish,toField,coords,mul,add,cast_mod,Nat.cast_mul,Nat.cast_add]

private theorem cast_raw (a : Triple) :
    let s := start (· + ·) (· - ·) (· * ·) a.coords.x a.coords.y a.coords.z
    let next := step (· + ·) (· - ·) (· * ·) (F := K) false
    (rawDoubles a).coords = finish (· + ·) (· * ·) XYZ.mk
      (step (· + ·) (· - ·) (· * ·) true (next (next (next s)))) := by
  unfold rawDoubles
  dsimp only
  rw [cast_finish,cast_step,cast_step,cast_step,cast_step,cast_start]

end Tangent

theorem fourDoubles_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (hz : a.z < p) : represents a.fourDoubles.coords (16 • q) := by
  by_cases zero : a.z = 0
  · have hq := (infinity_test ha).mp (by simp [coords,zero])
    rw [fourDoubles_infinity _ zero,hq,nsmul_zero]
    exact ⟨1,one_ne_zero,by simp [coords,scale,xyz]⟩
  have hq : q ≠ 0 := by
    intro h
    have he : (a.z : K) = 0 := (infinity_test ha).mpr h
    apply zero
    simpa only [ZMod.val_natCast,modulus_eq,Nat.mod_eq_of_lt hz,ZMod.val_zero]
      using congrArg ZMod.val he
  have hs : invariant (start (· + ·) (· - ·) (· * ·) a.coords.x a.coords.y a.coords.z) q := by
    obtain ⟨z,nz,eq⟩ := ha
    refine ⟨hq,z,nz,?_⟩
    cases q with
    | zero => exact absurd rfl hq
    | some x y h =>
      rw [eq]
      simp only [xyz,scale,mul_one,start_encode]
  have h := (advance (advance (advance (advance hs).1).1).1).2
  rw [← mul_smul,← mul_smul,← mul_smul] at h
  have eq : a.fourDoubles = rawDoubles a := by simp [fourDoubles,zero]
  rw [eq,cast_raw]
  exact h
end P521.Spec.Triple
