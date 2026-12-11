import Cofactor

namespace P521.Spec
open P521.Projective

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

def twice (a : XYZ K) : XYZ K :=
  let xx := a.x^2
  let yy := a.y^2
  let zz := a.z^2
  let xy := 2*(a.x*a.y)
  let yz := 2*(a.y*a.z)
  let xz := 2*(a.x*a.z)
  let u := 3*(xz-curve.a₆*zz)
  let v := 3*(curve.a₆*xz-3*zz-xx)
  let w := 3*(xx-zz)
  ⟨xy*(yy+u)-yz*v,(yy+u)*(yy-u)+w*v,4*(yz*yy)⟩

-- The first two coordinates agree identically. For the last, we need
-- the curve equation in homogeneous coordinates, including at infinity.
theorem twice_eq {a : XYZ K} {p : curve.Point} (ha : represents a p) :
    twice a = plus curve.a₆ a a := by
  have eq : a.y^2*a.z = a.x^3-3*a.x*a.z^2+curve.a₆*a.z^3 := by
    obtain ⟨r,_,rfl⟩ := ha
    cases p with
    | zero => simp [scale,xyz]
    | some x y h =>
      simp only [scale,xyz]
      linear_combination r^3 * cubic h
  simp only [twice,plus,XYZ.mk.injEq]
  refine ⟨by ring,by ring,?_⟩
  linear_combination 6*a.y * eq

theorem doubling {a : XYZ K} {p : curve.Point} (ha : represents a p) :
    represents (twice a) (2 • p) := by
  rw [twice_eq ha,two_smul]
  exact addition ha ha

-- The 521st bit seeds the accumulator. Every subsequent digit contributes
-- four more bits, most significant first.
def radix16 : Nat → List (Fin 16) → Nat
  | k, [] => k
  | k, d::ds => radix16 (16*k+d.val) ds

def windows (table : Fin 16 → XYZ K) : XYZ K → List (Fin 16) → XYZ K
  | r, [] => r
  | r, d::ds =>
    let shifted := twice (twice (twice (twice r)))
    windows table (plus curve.a₆ shifted (table d)) ds

theorem window_product {p : curve.Point} {table : Fin 16 → XYZ K}
    (ht : ∀ i, represents (table i) (i.val • p))
    (ds : List (Fin 16)) {r : XYZ K} {k : Nat} (hr : represents r (k • p)) :
    represents (windows table r ds) (radix16 k ds • p) := by
  induction ds generalizing r k with
  | nil => exact hr
  | cons d ds ih =>
    apply ih
    have h := addition (doubling (doubling (doubling (doubling hr)))) (ht d)
    rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← add_smul] at h
    exact h

-- The table is built in increasing order. Slot i is ready when we
-- write slots 2i and 2i+1. Zero is represented implicitly by lookup.
def entry (a : XYZ K) (i : Nat) : XYZ K :=
  if i = 0 then ⟨0,1,0⟩ else if i = 1 then a else
    let d := twice (entry a (i/2))
    if i%2 = 0 then d else plus curve.a₆ d a
termination_by i

theorem entry_correct {a : XYZ K} {p : curve.Point} (ha : represents a p)
    (i : Nat) : represents (entry a i) (i • p) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [entry]
    split
    · subst i
      rw [zero_smul ℕ p]
      exact ⟨1,one_ne_zero,by simp [scale,xyz]⟩
    split
    · subst i
      simpa using ha
    have d := doubling (ih (i/2) (by omega))
    rw [← mul_smul] at d
    dsimp only
    split
    · rwa [show 2 * (i / 2) = i by omega] at d
    · have h := addition d ha
      rwa [← succ_nsmul,show 2 * (i / 2) + 1 = i by omega] at h

-- Underflow in the word subtraction selects exactly one nonzero slot.
theorem lookup_bit (x i : BitVec 64) (hx : x < 16) (hi : i < 16) :
    ((x ^^^ i) - 1) >>> 63 = if x = i then 1 else 0 := by
  have small : ∀ a b : Fin 16,
      let u := BitVec.ofNat 64 a.val
      let v := BitVec.ofNat 64 b.val
      ((u ^^^ v) - 1) >>> 63 = if u = v then 1 else 0 := by decide +kernel
  simpa using small ⟨x.toNat,hx⟩ ⟨i.toNat,hi⟩

def chunks (k : Nat) : Nat → List (Fin 16)
  | 0 => []
  | n+1 => chunks (k/16) n ++ [⟨k%16,by omega⟩]

theorem chunks_eq (k n : Nat) :
    radix16 (k/16^n) (chunks k n) = k := by
  have snoc (ds : List (Fin 16)) (d : Fin 16) (x : Nat) :
      radix16 x (ds ++ [d]) = 16 * radix16 x ds + d.val := by
    induction ds generalizing x with
    | nil => rfl
    | cons _ _ ih => exact ih _
  induction n generalizing k with
  | zero => simp [chunks,radix16]
  | succ n ih =>
    rw [chunks,snoc,pow_succ',← Nat.div_div_eq_div_mul,ih]
    exact (Nat.div_add_mod k 16)

theorem window_full {a : XYZ K} {p : curve.Point} (ha : represents a p)
    (k : Nat) (hk : k < 2^521) :
    represents (windows (fun d => entry a d.val)
      (if k < 2^520 then ⟨0,1,0⟩ else a) (chunks k 130)) (k • p) := by
  have seed : represents (if k < 2^520 then ⟨0,1,0⟩ else a) ((k/16^130) • p) := by
    split
    · rw [show k/16^130 = 0 by omega,zero_smul ℕ p]
      exact ⟨1,one_ne_zero,by simp [scale,xyz]⟩
    · rw [show k/16^130 = 1 by omega,one_smul]
      exact ha
  have h := window_product (fun i => entry_correct ha i.val) (chunks k 130) seed
  rwa [chunks_eq] at h

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.doubling, ``P521.Spec.window_product,
      ``P521.Spec.lookup_bit, ``P521.Spec.window_full] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
