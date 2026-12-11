import Group
import Projective

namespace P521.Spec
open WeierstrassCurve.Affine P521.Projective

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

abbrev K := ZMod modulus

def xyz : curve.Point → XYZ K
  | .zero => ⟨0,1,0⟩
  | .some x y _ => ⟨x,y,1⟩

def killed (q : curve.Point) := n • q = 0

theorem neg_y (x y : K) : curve.negY x y = -y := by
  simp [negY,curve]

theorem cubic {x y : K} (h : curve.Nonsingular x y) :
    y^2 = x^3-3*x+curve.a₆ := by
  have eq := (equation_iff _ _).mp ((nonsingular_iff _ _).mp h).1
  simpa [curve, sub_eq_add_neg] using eq

theorem killed.add {p q : curve.Point} (hp : killed p) (hq : killed q) :
    killed (p+q) := by
  unfold killed at *
  rw [nsmul_add, hp, hq, add_zero]

theorem killed.neg {p : curve.Point} (hp : killed p) : killed (-p) := by
  unfold killed at *
  rw [smul_neg n p, hp, neg_zero]

-- The n-torsion subgroup has no nonidentity point of order two.
theorem y_nonzero (q : curve.Point) (hq : killed q) : (xyz q).y ≠ 0 := by
  cases q with
  | zero => exact one_ne_zero
  | some x y h =>
    change y ≠ 0
    intro hy
    have hd := Point.add_self_of_Y_eq (h₁ := h) (by rw [neg_y, hy, neg_zero])
    unfold killed at hq
    rw [show n = n/2*2+1 by decide, add_smul, one_smul, mul_smul, two_smul,
      hd, nsmul_zero, zero_add] at hq
    exact Point.some_ne_zero h hq

theorem coordinates {x y u v : K} (h : curve.Nonsingular x y) (j : curve.Nonsingular u v)
    (ne : ¬(x = u ∧ y = curve.negY u v)) :
    xyz (.some x y h + .some u v j) = result x y u (curve.slope x u y v) := by
  rw [Point.add_some ne]
  simp only [xyz, result, addY, neg_y, negAddY, addX,
    show curve.a₁ = 0 by rfl, show curve.a₂ = 0 by rfl, zero_mul, add_zero, sub_zero,
    XYZ.mk.injEq]
  exact ⟨trivial, by ring, trivial⟩

theorem double_coordinates {x y : K} (h : curve.Nonsingular x y)
    (hy : y ≠ -y) :
    xyz (.some x y h + .some x y h) = result x y x ((3*x^2-3)/(2*y)) := by
  have ne : y ≠ curve.negY x y := by rwa [neg_y]
  rw [coordinates h h (fun e => ne e.2), slope_of_Y_ne rfl ne, neg_y]
  simp only [show curve.a₂ = 0 by rfl, show curve.a₄ = -3 by rfl,
    show curve.a₁ = 0 by rfl, mul_zero, zero_mul, add_zero, neg_zero,
    ← two_mul, sub_eq_add_neg, neg_neg]

theorem secant_coordinates {x y u v : K} (h : curve.Nonsingular x y)
    (j : curve.Nonsingular u v) (ne : x ≠ u) :
    xyz (.some x y h + .some u v j) = result x y u ((y-v)/(x-u)) := by
  rw [coordinates h j (fun e => ne e.1), slope_of_X_ne ne]

end P521.Spec

namespace P521.Spec
open WeierstrassCurve.Affine P521.Projective

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

-- A nonzero scale excludes the all-zero triple, including at infinity.
def represents (a : XYZ K) (q : curve.Point) :=
  ∃ r : K, r ≠ 0 ∧ a = scale r (xyz q)

theorem double_rep {x y : K} (h : curve.Nonsingular x y)
    (hp : killed (.some x y h)) :
    represents (pair curve.a₆ x y x y) (.some x y h + .some x y h) := by
  have ny : y ≠ 0 := y_nonzero _ hp
  have ne := mul_ne_zero (show (2 : K) ≠ 0 by decide) ny
  have ns : y ≠ -y := by
    intro e
    exact ne (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)
  refine ⟨(pair curve.a₆ x y x y).z, ?_, ?_⟩
  · rw [double_z _ _ _ (cubic h)]
    exact pow_ne_zero _ ne
  · rw [double_coordinates h ns]
    exact tangent _ _ _ (cubic h) ne

theorem finite_rep {x y u v : K} (h : curve.Nonsingular x y) (j : curve.Nonsingular u v)
    (hp : killed (.some x y h)) (hq : killed (.some u v j)) :
    represents (pair curve.a₆ x y u v) (.some x y h + .some u v j) := by
  by_cases eq : x = u
  · subst u
    have eqsq : v^2 = y^2 := (cubic j).trans (cubic h).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eqsq with hv | hv
    · subst v
      exact double_rep h hp
    · subst v
      rw [Point.add_of_Y_eq rfl (by rw [neg_y,neg_neg]), opposite]
      obtain ⟨r,hr,he⟩ := double_rep h hp
      refine ⟨(pair curve.a₆ x y x y).y, ?_, ?_⟩
      · rw [he]
        exact mul_ne_zero hr (y_nonzero _ (hp.add hp))
      · simp [scale, xyz]
  · refine ⟨(pair curve.a₆ x y u v).z, ?_, ?_⟩
    · have hn := y_nonzero _ (hp.add hq.neg)
      rw [Point.neg_some, secant_coordinates _ _ eq, neg_y] at hn
      rw [secant_scale _ _ _ _ _ (cubic h) (cubic j) eq]
      exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr eq))) hn
    · rw [secant_coordinates h j eq]
      exact secant _ _ _ _ _ (cubic h) (cubic j) eq

theorem canonical_rep (p q : curve.Point) (hp : killed p) (hq : killed q) :
    represents (plus curve.a₆ (xyz p) (xyz q)) (p+q) := by
  cases p with
  | zero =>
    change represents (plus curve.a₆ ⟨0,1,0⟩ (xyz q)) (0+q)
    rw [zero_add, identity]
    exact ⟨_,y_nonzero q hq,rfl⟩
  | some x y h =>
    cases q with
    | zero =>
      rw [symmetric]
      exact ⟨_,y_nonzero _ hp,identity _ _⟩
    | some u v j => exact finite_rep h j hp hq

theorem complete_add {a b : XYZ K} {p q : curve.Point} (hp : killed p) (hq : killed q)
    (ha : represents a p) (hb : represents b q) :
    represents (plus curve.a₆ a b) (p+q) := by
  obtain ⟨r,hr,rfl⟩ := ha
  obtain ⟨s,hs,rfl⟩ := hb
  obtain ⟨t,ht,he⟩ := canonical_rep p q hp hq
  refine ⟨(r*s)^2*t, mul_ne_zero (pow_ne_zero _ (mul_ne_zero hr hs)) ht, ?_⟩
  rw [homogeneous, he]
  simp [scale,mul_assoc]

end P521.Spec
