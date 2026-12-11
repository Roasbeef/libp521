import Arithmetic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace P521

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

theorem prime_p : Nat.Prime p := by
  apply lucas_lehmer_sufficiency 521 (by decide)
  apply (LucasLehmer.residue_eq_zero_iff_sMod_eq_zero 521 (by decide)).mpr
  decide +kernel

theorem inverse_correct (x : Nat) (hx : 0 < x) (hb : x < p) :
    x * invChain.eval x % p = 1 := by
  apply inverse_of_fermat
  have cop := (prime_p.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx hb)).symm
  exact Nat.ModEq.pow_card_sub_one_eq_one prime_p cop

end P521

namespace P521.Spec

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

-- A literal keeps reduction of ZMod independent of the exponentiation threshold.
abbrev modulus : Nat := 0x01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem modulus_eq : modulus = p := by decide
instance : Fact modulus.Prime := ⟨by rw [modulus_eq]; exact prime_p⟩

def curve : WeierstrassCurve.Affine (ZMod modulus) :=
  ⟨0, 0, 0, -3, coeffB⟩

theorem generator_nonsingular : curve.Nonsingular G.x G.y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  decide +kernel

def generator : curve.Point := .some _ _ generator_nonsingular

section
variable {A : Type} [AddCommGroup A] (g : A) (hg : n • g = 0)

include hg

theorem reduce_action (k : Nat) : (k%n) • g = k • g := by
  conv => rhs; rw [← Nat.mod_add_div k n, add_smul, Nat.mul_comm n, mul_smul, hg,
    smul_zero, add_zero]

theorem hd_agreement (d t : Nat) : ((d+t)%n) • g = d • g + t • g := by
  rw [reduce_action g hg, add_smul]

theorem schnorr_equation (k e d : Nat) :
    response k e d • g - e • (d • g) = k • g := by
  rw [response, hd_agreement g hg, mul_smul, add_sub_cancel_right]

theorem aggregate_equation (a b e d f : Nat) :
    ((response a e d + response b e f)%n) • g - e • (d • g + f • g) =
      a • g + b • g := by
  rw [hd_agreement g hg, response, response, hd_agreement g hg, hd_agreement g hg,
    mul_smul, mul_smul, smul_add, add_add_add_comm, add_sub_cancel_right]

end
end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.inverse_correct, ``P521.Spec.generator_nonsingular,
      ``P521.Spec.hd_agreement, ``P521.Spec.schnorr_equation, ``P521.Spec.aggregate_equation,
      ``P521.Spec.scalarAdd_eq, ``P521.carry_eq, ``P521.borrow_eq, ``P521.Spec.scan_eq] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
