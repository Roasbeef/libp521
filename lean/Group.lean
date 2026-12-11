import Order
import PrimeN

namespace P521.Spec

theorem generator_order : addOrderOf generator = n := by
  let _ : Fact n.Prime := ⟨prime_n⟩
  apply addOrderOf_eq_prime generator_annihilated
  intro h
  cases h

-- The point loop always computes the double and the double plus the input.
def ladder (q r : curve.Point) : List Bool → curve.Point
  | [] => r
  | bit::bs => ladder q (if bit then r+r+q else r+r) bs

theorem ladder_eq (q : curve.Point) (k : Nat) (bs : List Bool) :
    ladder q (k • q) bs = digits k bs • q := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    rw [ladder, digits, ← ih]
    cases b <;> simp [add_smul, mul_smul, two_smul]

theorem normalize_key (d y : Nat) (h : d < n) :
    signed d y • generator =
      if y % 2 = 0 then d • generator else -(d • generator) := by
  unfold signed
  split
  · rfl
  · rw [reduce_action generator generator_annihilated]
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul, Nat.sub_add_cancel h.le, generator_annihilated]

theorem public_derivation (d t : Nat) :
    ((d+t)%n) • generator = d • generator + t • generator :=
  hd_agreement generator generator_annihilated d t

theorem schnorr_response (k e d : Nat) :
    response k e d • generator - e • (d • generator) = k • generator :=
  schnorr_equation generator generator_annihilated k e d

theorem musig_response (a b e d f : Nat) :
    ((response a e d + response b e f)%n) • generator -
      e • (d • generator + f • generator) = a • generator + b • generator :=
  aggregate_equation generator generator_annihilated a b e d f

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.generator_order, ``P521.Spec.ladder_eq,
      ``P521.Spec.normalize_key, ``P521.Spec.public_derivation, ``P521.Spec.schnorr_response,
      ``P521.Spec.musig_response] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
