import Proofs

namespace P521.Spec.Certificate

open WeierstrassCurve.Affine
abbrev F := ZMod modulus

-- Each finite entry certifies its coordinates and a nonvertical tangent.
def entry (x y : F) (h : y^2 = x^3 - 3*x + curve.a₆ ∧ y ≠ -y) : curve.Point :=
  .some x y (by
    rw [nonsingular_iff, equation_iff]
    constructor
    · simpa [curve, sub_eq_add_neg] using h.1
    · right; simpa [curve] using h.2)

private theorem coordinates {x y u v : F} {h : curve.Nonsingular x y}
    {k : curve.Nonsingular u v} (hx : x = u) (hy : y = v) :
    Point.some _ _ h = Point.some _ _ k := by
  subst u; subst v; rfl

-- The witness m lets the kernel check a product in place of an inverse.
theorem step {x y u v X Y : F} (m : F)
    {a : curve.Nonsingular x y} {b : curve.Nonsingular u v}
    {c : curve.Nonsingular X Y}
    (hn : ¬(x = u ∧ y = curve.negY u v))
    (hm : if x = u then y = v ∧
      3*x^2 + 2*curve.a₂*x + curve.a₄ - curve.a₁*y = m*(y-curve.negY u v)
      else y-v = m*(x-u))
    (hx : curve.addX x u m = X) (hy : curve.addY x u y m = Y) :
    Point.some _ _ a + Point.some _ _ b = Point.some _ _ c := by
  have hs : curve.slope x u y v = m := by
    split at hm
    · rename_i he
      obtain ⟨rfl, hm⟩ := hm
      subst u
      have ne : y ≠ curve.negY x y := fun h => hn ⟨rfl,h⟩
      rw [slope_of_Y_ne rfl ne]
      exact (div_eq_iff (sub_ne_zero.mpr ne)).mpr hm
    · rename_i he
      rw [slope_of_X_ne he]
      exact (div_eq_iff (sub_ne_zero.mpr he)).mpr hm
  rw [Point.add_some hn]
  apply coordinates
  · change curve.addX x u (curve.slope x u y v) = X
    rwa [hs]
  · change curve.addY x u y (curve.slope x u y v) = Y
    rwa [hs]

theorem twice {k : Nat} {P Q : curve.Point} (h : k • generator = P)
    (e : P + P = Q) : (2*k) • generator = Q := by
  rw [mul_smul, h, two_smul, e]

theorem nextG {k : Nat} {P Q : curve.Point} (h : k • generator = P)
    (e : P + generator = Q) : (k+1) • generator = Q := by
  rw [succ_nsmul, h, e]

theorem start : 1 • generator = generator := one_nsmul _

end P521.Spec.Certificate
