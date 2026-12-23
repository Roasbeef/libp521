import SchnorrCurve

namespace P521.Waystone

open Spec

-- Both sides are normalized, with the zero triple representing the identity.
def equation (pk r : J) (s e : Nat) : Bool :=
  let lhs := base s
  let rhs := plus [r, times e pk]
  lhs.z == rhs.z && lhs.x == rhs.x && lhs.y == rhs.y

theorem equation_iff (pk r : J) (P R : SchnorrCurve.Point) (s e : Nat)
    (hp : pk = affinePoint P) (hr : r = affinePoint R) (hs : s < n) :
    equation pk r s e = true ↔ s • generator = R + e • P := by
  have rhs : plus [r, times e pk] = affinePoint (R + e • P) := by
    rw [hp, hr, times_correct]
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      using plus_correct [R, e • P]
  have same (a b : J) : (a.z == b.z && a.x == b.x && a.y == b.y) = true ↔ a = b := by
    cases a
    cases b
    simp only [Bool.and_eq_true, beq_iff_eq, J.mk.injEq]
    tauto
  unfold equation
  rw [base_affine _ hs, rhs]
  exact (same _ _).trans affine_injective.eq_iff

end P521.Waystone
