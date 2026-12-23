import Complete

/-!
The integer formulas use arbitrary representatives modulo p. Casting to
the field preserves the equality test, literals and arithmetic, even
when a difference is negative or the denominator is zero modulo p.
-/
namespace P521.Waystone.Field
open Spec

set_option exponentiation.threshold 2048

theorem residue (x : ℤ) : ((x : K).val : ℤ) = x % p := by
  rw [ZMod.val_intCast,modulus_eq]

theorem cast_eq (x y : ℤ) : (x : K) = (y : K) ↔ x % p = y % p := by
  rw [ZMod.intCast_eq_intCast_iff',modulus_eq]

theorem cast_lit (n : ℕ) : ((n : ℤ) : K) = (n : K) := Int.cast_natCast n

theorem cast_sub (x y : ℤ) : ((x - y : ℤ) : K) = (x : K) - (y : K) := Int.cast_sub x y

theorem cast_mul (x y : ℤ) : ((x * y : ℤ) : K) = (x : K) * (y : K) := Int.cast_mul x y

-- These definitions follow fv521.Fe.finv and fv521.fe_field.fdiv.
def finv (x : ℤ) : ℤ := x ^ (p - 2) % p

def fdiv (x y : ℤ) : ℤ := x * finv y

theorem cast_finv (x : ℤ) : (finv x : K) = (x : K)⁻¹ := by
  unfold finv
  rw [← modulus_eq,ZMod.intCast_mod,Int.cast_pow]
  by_cases hx : (x : K) = 0
  · rw [hx,zero_pow (by decide : modulus - 2 ≠ 0),inv_zero]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ,show modulus - 2 + 1 = modulus - 1 by decide]
  exact ZMod.pow_card_sub_one_eq_one hx

theorem cast_fdiv (x y : ℤ) : (fdiv x y : K) = (x : K) / (y : K) := by
  rw [fdiv,cast_mul,cast_finv,div_eq_mul_inv]

end P521.Waystone.Field

open Lean Elab Command in
run_cmd do
  for name in [``P521.Waystone.Field.residue, ``P521.Waystone.Field.cast_eq,
      ``P521.Waystone.Field.cast_lit, ``P521.Waystone.Field.cast_sub,
      ``P521.Waystone.Field.cast_mul, ``P521.Waystone.Field.cast_finv,
      ``P521.Waystone.Field.cast_fdiv] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([ ``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
