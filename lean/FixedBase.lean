import Window
import Coordinates

namespace P521.Spec
open P521.Projective

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

-- The sign bit of one group is the carry into the next. The incoming
-- carry affects the magnitude but never changes the outgoing carry.
def signBit (k : Nat) := (k%32)/16
def magnitude (k c : Nat) :=
  if signBit k = 0 then k%32+c else 32-(k%32+c)

theorem magnitude_bound (k c : Nat) (hc : c ≤ 1) : magnitude k c ≤ 16 := by
  unfold magnitude signBit
  split <;> omega

def signedEntry (a : XYZ K) (k c : Nat) : XYZ K :=
  let t := entry a (magnitude k c)
  if signBit k = 0 then t else ⟨t.x,-t.y,t.z⟩

def term (p : curve.Point) (k c : Nat) : curve.Point :=
  if signBit k = 0 then magnitude k c • p else -(magnitude k c • p)

theorem signed_correct {a : XYZ K} {p : curve.Point} (ha : represents a p)
    (k c : Nat) : represents (signedEntry a k c) (term p k c) := by
  have h := entry_correct ha (magnitude k c)
  unfold signedEntry term
  dsimp only
  split
  · exact h
  · exact negate_coordinates h

theorem recode (p : curve.Point) (k c : Nat) (hc : c ≤ 1) :
    term p k c + (k/32 + signBit k) • (32 • p) = (k+c) • p := by
  rw [← mul_smul]
  unfold term
  split
  · rw [← add_smul]
    congr 1
    unfold magnitude signBit at *
    split <;> omega
  · rw [neg_add_eq_iff_eq_add]
    rw [← add_smul]
    congr 1
    unfold magnitude signBit at *
    split <;> omega

-- Unlike the variable-base table, this scan includes slot sixteen.
theorem lookup_base_bit (x i : BitVec 64) (hx : x < 17) (hi : i < 17) :
    ((x ^^^ i) - 1) >>> 63 = if x = i then 1 else 0 := by
  have small : ∀ a b : Fin 17,
      let u := BitVec.ofNat 64 a.val
      let v := BitVec.ofNat 64 b.val
      ((u ^^^ v) - 1) >>> 63 = if u = v then 1 else 0 := by decide +kernel
  simpa using small ⟨x.toNat,hx⟩ ⟨i.toNat,hi⟩

-- Advance the public base during table construction by doubling the
-- sixteenth multiple. The accumulator receives one signed point per row.
def fixed : Nat → XYZ K → XYZ K → Nat → Nat → XYZ K
  | 0, _, r, _, _ => r
  | n+1, a, r, k, c =>
    fixed n (twice (entry a 16)) (plus curve.a₆ r (signedEntry a k c))
      (k/32) (signBit k)

theorem fixed_correct (n : Nat) {a r : XYZ K} {p q : curve.Point}
    (ha : represents a p) (hr : represents r q)
    (k c : Nat) (hc : c ≤ 1) (hk : 2*k+c < 32^n) :
    represents (fixed n a r k c) (q + (k+c) • p) := by
  induction n generalizing a r p q k c with
  | zero =>
    rw [pow_zero] at hk
    rw [fixed,show k+c=0 by omega,zero_smul ℕ p,add_zero]
    exact hr
  | succ n ih =>
    have next := doubling (entry_correct ha 16)
    rw [← mul_smul] at next
    have step := addition hr (signed_correct ha k c)
    rw [pow_succ] at hk
    have h := ih next step (k/32) (signBit k)
      (by unfold signBit; omega) (by unfold signBit; omega)
    rw [add_assoc,show 2*16 = (32 : Nat) by decide,recode p k c hc] at h
    exact h

theorem generator_product (k : Nat) (hk : k < 2^521) :
    represents (fixed 105 (xyz generator) ⟨0,1,0⟩ k 0) (k • generator) := by
  have h := fixed_correct 105 (p := generator) (q := 0)
    (a := xyz generator) (r := ⟨0,1,0⟩)
    ⟨1,one_ne_zero,by simp [scale]⟩ ⟨1,one_ne_zero,by simp [scale,xyz]⟩
    k 0 (by decide) (by omega)
  rwa [zero_add,Nat.add_zero] at h

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.magnitude_bound, ``P521.Spec.lookup_base_bit, ``P521.Spec.generator_product] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
