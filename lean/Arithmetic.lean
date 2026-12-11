import Spec

namespace P521

-- Each transition emits the low word and carries the quotient.
def carry : List Nat → Nat → Nat
  | [], c => c
  | a::xs, c => (a+c)%W + W * carry xs ((a+c)/W)

theorem carry_eq (xs : List Nat) (c : Nat) : carry xs c = value xs + c := by
  induction xs generalizing c with
  | nil => simp [carry, value]
  | cons a xs ih =>
    simp only [carry, value, ih]
    have := Nat.mod_add_div (a+c) W
    grind

-- A borrow consumes at most one unit of the next word.
def borrow : List Nat → Nat → Nat
  | [], _ => 0
  | a::xs, c => (a+W-c)%W + W * borrow xs (if a < c then 1 else 0)

theorem borrow_eq (xs : List Nat) (c : Nat) (hc : c ≤ 1)
    (hw : ∀ a ∈ xs, a < W) (h : c ≤ value xs) : borrow xs c + c = value xs := by
  induction xs generalizing c with
  | nil => simp [value] at h; simp [borrow,h,value]
  | cons a xs ih =>
    simp only [borrow, value] at *
    have ha := hw a (by simp)
    have rest : ∀ b ∈ xs, b < W := fun b hb => hw b (by simp [hb])
    split
    · have hi := ih 1 (by decide) rest (by unfold W at *; omega)
      unfold W at *
      omega
    · have hi := ih 0 (by decide) rest (Nat.zero_le _)
      unfold W at *
      omega

namespace Spec

def scalarAdd (a b : Nat) := if a+b < n then a+b else a+b-n

theorem scalarAdd_eq (a b : Nat) (ha : a ≤ n) (hb : b < n) :
    scalarAdd a b = (a+b)%n := by
  unfold scalarAdd n at *
  split <;> omega

-- Both scalar multiplication and wide reduction scan a big-endian bit string.
def scan (a z : Nat) : List Bool → Nat
  | [] => z
  | b::bs => scan a ((2*z + (if b then a else 0))%n) bs

def digits (z : Nat) : List Bool → Nat
  | [] => z
  | b::bs => digits (2*z + (if b then 1 else 0)) bs

theorem scan_eq (a z : Nat) (bs : List Bool) :
    scan a (a*z%n) bs = a*digits z bs%n := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    simp only [scan, digits]
    rw [← ih]
    congr 1
    rw [Nat.mul_comm 2, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    cases b <;> simp <;> congr 1 <;> grind

end Spec
end P521
