import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace P521.Projective

structure XYZ (K : Type) where
  x : K
  y : K
  z : K

variable {K : Type} [CommRing K]

def scale (k : K) (a : XYZ K) : XYZ K := ⟨k*a.x,k*a.y,k*a.z⟩

def plus (b : K) (p q : XYZ K) : XYZ K :=
  let xx := p.x*q.x
  let yy := p.y*q.y
  let zz := p.z*q.z
  let xy := (p.x+p.y)*(q.x+q.y)-(xx+yy)
  let yz := (p.y+p.z)*(q.y+q.z)-(yy+zz)
  let xz := (p.x+p.z)*(q.x+q.z)-(xx+zz)
  let u := 3*(xz-b*zz)
  let v := 3*(b*xz-3*zz-xx)
  let w := 3*(xx-zz)
  ⟨xy*(yy+u)-yz*v,(yy+u)*(yy-u)+w*v,yz*(yy-u)+xy*w⟩

theorem homogeneous (b r s : K) (p q : XYZ K) :
    plus b (scale r p) (scale s q) = scale ((r*s)^2) (plus b p q) := by
  simp only [plus, scale, XYZ.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem symmetric (b : K) (p q : XYZ K) : plus b p q = plus b q p := by
  simp only [plus, XYZ.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem identity (b : K) (p : XYZ K) :
    plus b ⟨0,1,0⟩ p = scale p.y p := by
  simp only [plus, scale, XYZ.mk.injEq]
  constructor
  · ring
  constructor <;> ring

def pair (b x y u v : K) := plus b ⟨x,y,1⟩ ⟨u,v,1⟩

set_option maxHeartbeats 3000000

theorem secant_z (b x y u v : K) (h : y^2 = x^3-3*x+b) (j : v^2 = u^3-3*u+b) :
    (pair b x y u v).z = y*(x-u)^3 - (y+v)*((2*x+u)*(x-u)^2-(y+v)^2) := by
  simp only [pair, plus]
  grind

theorem secant_x (b x y u v : K) (h : y^2 = x^3-3*x+b) (j : v^2 = u^3-3*u+b) :
    (x-u)^2*(pair b x y u v).x =
      ((y-v)^2-(x+u)*(x-u)^2)*(pair b x y u v).z := by
  simp only [pair, plus]
  grind

theorem secant_y (b x y u v : K) (h : y^2 = x^3-3*x+b) (j : v^2 = u^3-3*u+b) :
    (x-u)*((pair b x y u v).y+y*(pair b x y u v).z) =
      (y-v)*(x*(pair b x y u v).z-(pair b x y u v).x) := by
  simp only [pair, plus]
  grind

end P521.Projective

namespace P521.Projective
set_option maxHeartbeats 3000000

section
variable {K : Type} [CommRing K]

theorem double_z (b x y : K) (h : y^2 = x^3-3*x+b) :
    (pair b x y x y).z = (2*y)^3 := by
  simp only [pair, plus]
  grind

theorem double_x (b x y : K) (h : y^2 = x^3-3*x+b) :
    (2*y)^2*(pair b x y x y).x =
      ((3*x^2-3)^2-(x+x)*(2*y)^2)*(pair b x y x y).z := by
  simp only [pair, plus]
  grind

theorem double_y (b x y : K) (h : y^2 = x^3-3*x+b) :
    (2*y)*((pair b x y x y).y+y*(pair b x y x y).z) =
      (3*x^2-3)*(x*(pair b x y x y).z-(pair b x y x y).x) := by
  simp only [pair, plus]
  grind

theorem opposite (b x y : K) :
    pair b x y x (-y) = ⟨0,(pair b x y x y).y,0⟩ := by
  simp only [pair, plus, XYZ.mk.injEq]
  constructor
  · ring
  constructor <;> ring

end

section
variable {K : Type} [Field K]

def result (x y u m : K) : XYZ K :=
  let X := m^2-x-u
  ⟨X, m*(x-X)-y, 1⟩

theorem line (r : XYZ K) (x y u t d : K) (hd : d ≠ 0)
    (hx : d^2*r.x = (t^2-(x+u)*d^2)*r.z)
    (hy : d*(r.y+y*r.z) = t*(x*r.z-r.x)) :
    r = scale r.z (result x y u (t/d)) := by
  have h₁ : r.x = r.z*((t/d)^2-x-u) := by
    field_simp
    grind
  have h₂ : r.y = r.z*(t/d*(x-((t/d)^2-x-u))-y) := by
    rw [show r.z*(t/d*(x-((t/d)^2-x-u))-y) =
        t/d*(x*r.z-r.z*((t/d)^2-x-u))-y*r.z by ring, ← h₁]
    field_simp
    grind
  cases r
  simp only [scale, result, XYZ.mk.injEq, mul_one]
  exact ⟨h₁,h₂,trivial⟩

theorem secant (b x y u v : K) (h : y^2 = x^3-3*x+b) (j : v^2 = u^3-3*u+b)
    (ne : x ≠ u) :
    pair b x y u v = scale (pair b x y u v).z (result x y u ((y-v)/(x-u))) :=
  line _ _ _ _ _ _ (sub_ne_zero.mpr ne) (secant_x _ _ _ _ _ h j) (secant_y _ _ _ _ _ h j)

theorem tangent (b x y : K) (h : y^2 = x^3-3*x+b) (ne : 2*y ≠ 0) :
    pair b x y x y = scale (pair b x y x y).z (result x y x ((3*x^2-3)/(2*y))) :=
  line _ _ _ _ _ _ ne (double_x _ _ _ h) (double_y _ _ _ h)

theorem secant_scale (b x y u v : K) (h : y^2 = x^3-3*x+b)
    (j : v^2 = u^3-3*u+b) (ne : x ≠ u) :
    (pair b x y u v).z = -(x-u)^3 * (result x y u ((y-(-v))/(x-u))).y := by
  rw [secant_z _ _ _ _ _ h j]
  unfold result
  have := sub_ne_zero.mpr ne
  field_simp
  ring

end
end P521.Projective
