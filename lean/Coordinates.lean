import Cofactor

namespace P521.Spec
open WeierstrassCurve.Affine P521.Projective

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

theorem infinity_test {a : XYZ K} {q : curve.Point} (h : represents a q) :
    a.z = 0 ↔ q = 0 := by
  obtain ⟨r,hr,rfl⟩ := h
  cases q <;> simp [scale,xyz,hr,Point.zero_def]

-- Infinity maps to the sentinel pair (0,0) as inverse zero is zero.
theorem affine_coordinates {a : XYZ K} {q : curve.Point} (h : represents a q) :
    (a.x*a.z⁻¹,a.y*a.z⁻¹) = match q with
      | .zero => (0,0)
      | .some x y _ => (x,y) := by
  obtain ⟨r,hr,rfl⟩ := h
  cases q
  · simp [scale,xyz]
  · simp only [scale,xyz,mul_one,Prod.mk.injEq]
    constructor <;> field_simp

theorem negate_coordinates {a : XYZ K} {q : curve.Point} (h : represents a q) :
    represents ⟨a.x,-a.y,a.z⟩ (-q) := by
  obtain ⟨r,hr,rfl⟩ := h
  cases q with
  | zero =>
    refine ⟨-r,neg_ne_zero.mpr hr,?_⟩
    simp [scale,xyz,← Point.zero_def]
  | some x y h =>
    refine ⟨r,hr,?_⟩
    simp only [scale,xyz,Point.neg_some,neg_y,mul_neg]

theorem cross_products {a b : XYZ K} {p q : curve.Point}
    (ha : represents a p) (hb : represents b q) :
    (a.x*b.z = b.x*a.z ∧ a.y*b.z = b.y*a.z) ↔ p = q := by
  obtain ⟨r,hr,rfl⟩ := ha
  obtain ⟨s,hs,rfl⟩ := hb
  cases p <;> cases q <;> simp [scale,xyz,hr,hs]
  constructor
  · rintro ⟨hx,hy⟩
    constructor
    · apply mul_left_cancel₀ (mul_ne_zero hr hs)
      linear_combination hx
    · apply mul_left_cancel₀ (mul_ne_zero hr hs)
      linear_combination hy
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring

-- For an actual square the candidate raised to the second power must
-- recover the input. The converse is the check performed by lift.
theorem root_check (x : K) :
    (x^(2^519 : Nat))^2 = x ↔ ∃ y : K, y^2 = x := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨y,rfl⟩
    rw [← pow_mul, ← pow_mul, show 2 * (2^519 * 2) = modulus+1 by decide,
      pow_succ, ZMod.pow_card, sq]

-- The two roots have opposite parity because their values sum to p.
theorem parity_flip (y : K) (hy : y ≠ 0) :
    (-y).val % 2 = 1 - y.val % 2 := by
  let _ : NeZero y := ⟨hy⟩
  rw [ZMod.val_neg_of_ne_zero]
  have h := y.val_lt
  have odd : modulus % 2 = 1 := by decide
  omega

theorem lift_recovers {x y : K} (h : curve.Nonsingular x y) :
    let r := (x^3-3*x+curve.a₆)^(2^519 : Nat)
    (if r.val % 2 = y.val % 2 then r else -r) = y := by
  have hy : y ≠ 0 := by
    intro e
    exact no_vertical_tangent h (by simp [e])
  have sqr := (root_check _).mpr ⟨y,cubic h⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sqr.trans (cubic h).symm) with e | e
  · dsimp only
    rw [e,ite_eq_left rfl]
  · dsimp only
    rw [e,parity_flip y hy,neg_neg,ite_eq_right (by omega)]

-- Match the pair of natural residues returned by the translated Go method.
theorem affine_residues (x y z : Nat) {q : curve.Point}
    (h : represents ⟨x,y,z⟩ q) :
    (x*z^(p-2)%p,y*z^(p-2)%p) = match q with
      | .zero => (0,0)
      | .some u v _ => (u.val,v.val) := by
  have inv : (z : K)^(p-2) = (z : K)⁻¹ := by
    by_cases hz : (z : K) = 0
    · rw [hz,zero_pow (by decide : p-2 ≠ 0),inv_zero]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,show p-2+1 = modulus-1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hz
  have eq := affine_coordinates h
  dsimp only at eq
  rw [← inv] at eq
  have vals := congrArg (fun t : K × K => (t.1.val,t.2.val)) eq
  cases q <;> simpa only [← Nat.cast_pow,← Nat.cast_mul,ZMod.val_natCast,
    ZMod.val_zero,modulus_eq] using vals

-- A verified share commits to one adjusted nonce and one weighted key.
-- Summing the equations works for any roster length and any challenge.
structure Share where
  response : Nat
  nonce : curve.Point
  key : curve.Point

theorem aggregate_verified (xs : List Share) (e : Nat)
    (valid : ∀ s ∈ xs, s.response • generator = s.nonce + e • s.key) :
    ((xs.map Share.response).sum % n) • generator - e • (xs.map Share.key).sum =
      (xs.map Share.nonce).sum := by
  rw [reduce_action generator generator_annihilated,sub_eq_iff_eq_add]
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons,List.sum_cons,add_smul]
    rw [valid s (by simp),ih (fun a ha => valid a (by simp [ha])),add_add_add_comm,nsmul_add]

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.infinity_test, ``P521.Spec.affine_coordinates, ``P521.Spec.affine_residues,
      ``P521.Spec.negate_coordinates, ``P521.Spec.cross_products, ``P521.Spec.root_check,
      ``P521.Spec.lift_recovers, ``P521.Spec.aggregate_verified] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([ ``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
