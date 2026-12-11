import Window
import PointModel

namespace P521.Spec.Triple
open P521.Projective

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def coords (a : Triple) : XYZ K := ⟨a.x,a.y,a.z⟩

private theorem cast_mod (x : Nat) : ((x%p : Nat) : K) = x := by
  rw [← modulus_eq,ZMod.natCast_mod]

-- Each subtrahend is a reduced field operation. This keeps natural
-- subtraction from saturating before the cast to the field.
private theorem cast_sub (x y : Nat) (hy : y < p) :
    ((minus x y : Nat) : K) = (x : K)-y := by
  rw [minus,cast_mod,Nat.cast_sub (by omega),Nat.cast_add,
    ← modulus_eq,ZMod.natCast_self,add_zero]

theorem sum_correct (a b : Triple) {q r : curve.Point}
    (ha : represents a.coords q) (hb : represents b.coords r) :
    represents (a.sum b).coords (q+r) := by
  have eq : (a.sum b).coords = plus curve.a₆ a.coords b.coords := by
    simp (disch := apply Nat.mod_lt; decide) only [coords,sum,plus,cast_sub,
      add,mul,triple,cast_mod,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    rfl
  rw [eq]
  exact addition ha hb

theorem twice_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q) :
    represents a.twice.coords (2 • q) := by
  have eq : a.twice.coords = Spec.twice a.coords := by
    simp (disch := apply Nat.mod_lt; decide) only [coords,twice,Spec.twice,cast_sub,
      add,mul,triple,cast_mod,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,XYZ.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> (try simp only [curve]) <;> ring
  rw [eq]
  exact doubling ha

theorem row_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (i : Nat) : represents (a.row i).coords (i • q) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [row]
    split
    · subst i
      rw [zero_smul ℕ q]
      exact ⟨1,one_ne_zero,by simp [coords,scale,xyz]⟩
    split
    · subst i
      simpa using ha
    have d := twice_correct _ (ih (i/2) (by omega))
    rw [← mul_smul] at d
    dsimp only
    split
    · rwa [show 2 * (i / 2) = i by omega] at d
    · have h := sum_correct _ _ d ha
      rwa [← succ_nsmul,show 2 * (i / 2) + 1 = i by omega] at h

theorem scanDigits_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (k n : Nat) (hk : k < 2 * 16^n) : represents (a.scanDigits k n).coords (k • q) := by
  induction n generalizing k with
  | zero =>
    rw [scanDigits]
    split
    · subst k
      rw [zero_smul ℕ q]
      exact ⟨1,one_ne_zero,by simp [coords,scale,xyz]⟩
    · rw [show k = 1 by omega,one_smul]
      exact ha
  | succ n ih =>
    rw [pow_succ] at hk
    have h := ih (k/16) (by omega)
    have d := twice_correct _ (twice_correct _ (twice_correct _ (twice_correct _ h)))
    have next := sum_correct _ _ d (row_correct a ha (k%16))
    simp only [← mul_smul,← add_smul] at next
    rw [scanDigits]
    rwa [show 2 * (2 * (2 * (2 * (k/16)))) + k%16 = k by omega] at next

theorem mul_correct (a : Triple) {q : curve.Point} (ha : represents a.coords q)
    (k : Nat) (hk : k < 2^521) : represents (a.scanDigits k 130).coords (k • q) :=
  scanDigits_correct a ha k 130 hk

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.sum_correct, ``P521.Spec.Triple.twice_correct,
      ``P521.Spec.Triple.mul_correct] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
