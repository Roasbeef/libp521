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

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.sum_correct, ``P521.Spec.Triple.twice_correct] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
