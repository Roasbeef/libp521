import Product

namespace Perennial
noncomputable section
open P521 Limbs

-- At row i the cross terms start at column 2i+1. Column 2i is
-- already final. The row also finishes column 2i+1, leaving the
-- remaining words for the next, shorter row.
def offDiagonal : List w64 → List w64 → List w64
  | x::xs, t::ts =>
    let z := accumulate x xs ts 0
    t :: z.headD 0 :: offDiagonal xs z.tail
  | _, _ => []

theorem offDiagonal_eq (xs ts : List w64) (len : xs.length = ts.length) :
    (offDiagonal xs ts).length = 2*xs.length ∧
    valOf (offDiagonal xs ts) = cross (xs.map BitVec.toNat) + valOf ts := by
  induction xs generalizing ts with
  | nil => cases ts <;> simp_all [offDiagonal,cross,valOf,value]
  | cons x xs ih =>
    cases ts with
    | nil => simp at len
    | cons t ts =>
      rw [offDiagonal]
      obtain ⟨width,eq⟩ := accumulate_eq x xs ts 0 (by simpa using len)
      cases hz : accumulate x xs ts 0 with
      | nil => rw [hz] at width; simp at width
      | cons v vs =>
        rw [hz] at eq width
        obtain ⟨size,recEq⟩ := ih vs (by simp at width; omega)
        constructor
        · simp only [List.length_cons,List.tail_cons,size]
          omega
        · simp only [List.headD_cons,List.tail_cons,valOf,List.map_cons,value,cross,
            row_eq,Nat.add_zero] at recEq eq ⊢
          rw [recEq]
          grind

def squaresOnDiagonal : List w64 → List w64
  | [] => []
  | x::xs => x*x :: W64 (uint.Z x * uint.Z x / 2^64) :: squaresOnDiagonal xs

theorem squaresOnDiagonal_eq (xs : List w64) :
    (squaresOnDiagonal xs).length = 2*xs.length ∧
    valOf (squaresOnDiagonal xs) = diagonal (xs.map BitVec.toNat) := by
  induction xs with
  | nil => simp [squaresOnDiagonal,valOf,value,diagonal]
  | cons x xs ih =>
    obtain ⟨size,eq⟩ := ih
    have high : (W64 (uint.Z x * uint.Z x / 2^64)).toNat = x.toNat*x.toNat/2^64 := by
      have bound := mac_bound _ _ 0 0 x.isLt x.isLt (by decide) (by decide)
      unfold W at bound
      simp only [uint.Z,W64,BitVec.toNat_ofInt]
      rw [← Int.natCast_mul]
      generalize x.toNat*x.toNat = product at *
      omega
    constructor
    · simp only [squaresOnDiagonal,List.length_cons,size]
      omega
    · simp only [squaresOnDiagonal,valOf,List.map_cons,value,diagonal,high,
        BitVec.toNat_mul,W] at eq ⊢
      rw [eq]
      omega


-- The Go code leaves the carry from doubling in the register for
-- the diagonal addition. Prove it is zero before using the adder again.
def squareWords (xs : List w64) :=
  let off := offDiagonal xs (List.replicate 9 0)
  let twice := Limbs.add off off 0
  (Limbs.add twice.1 (squaresOnDiagonal xs) twice.2).1

set_option exponentiation.threshold 2048
theorem squareWords_eq (xs : List w64) (len : xs.length = 9) (hx : valOf xs < p) :
    valOf (squareWords xs) = valOf xs * valOf xs := by
  let off := offDiagonal xs (List.replicate 9 0)
  let twice := Limbs.add off off 0
  obtain ⟨lo,ho⟩ := offDiagonal_eq xs (List.replicate 9 0) (by simp [len])
  obtain ⟨ld,hd⟩ := squaresOnDiagonal_eq xs
  rw [len] at lo ld
  rw [show valOf (List.replicate 9 0) = 0 by rfl,Nat.add_zero] at ho
  have split : valOf off + valOf off + valOf (squaresOnDiagonal xs) =
      valOf xs * valOf xs := by
    rw [hd,← Nat.two_mul,show valOf off = _ from ho,square_split]
    rfl
  have small : valOf xs * valOf xs < W^18 :=
    Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt hx hx) (by decide : p*p < W^18)
  obtain ⟨ltw,htw⟩ := Limbs.add_eq off off 0 rfl (by decide)
  change off.length = 18 at lo
  change (squaresOnDiagonal xs).length = 18 at ld
  rw [lo] at ltw htw
  change twice.1.length = 18 at ltw
  change valOf twice.1 + W^18 * twice.2.toNat = valOf off + valOf off + 0 at htw
  have carry : twice.2.toNat = 0 := by unfold W at *; omega
  obtain ⟨ls,hs⟩ := Limbs.add_eq twice.1 (squaresOnDiagonal xs) twice.2
    (ltw.trans ld.symm) (by omega)
  rw [ltw,carry] at hs
  have bound := Limbs.bound (Limbs.add twice.1 (squaresOnDiagonal xs) twice.2).1
  rw [ls,ltw] at bound
  change valOf (Limbs.add twice.1 (squaresOnDiagonal xs) twice.2).1 = _
  unfold W at *
  omega

end
end Perennial
