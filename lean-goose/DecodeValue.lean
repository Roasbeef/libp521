import Decode

namespace Perennial
noncomputable section
open P521 Limbs
set_option exponentiation.threshold 2048

-- Reading from the end of the input produces the least significant
-- limb first. The remaining prefix still includes the two high bytes.
def readLimbs (bs : List w8) : Nat → List w64
  | 0 => []
  | i+1 => readLimbs bs i ++ [leToU64 ((bs.drop (58-8*i)).take 8).reverse]

theorem readLimbs_length (bs : List w8) (i : Nat) : (readLimbs bs i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [readLimbs,ih]

private theorem read_prefix (bs : List w8) (len : bs.length = 66) (i : Nat) (hi : i ≤ 8) :
    wideValue bs = valOf (readLimbs bs i) + W^i * wideValue (bs.take (66-8*i)) := by
  induction i with
  | zero =>
    rw [show 66-8*0 = bs.length by omega,List.take_length]
    change _ = 0 + 1 * _
    simp
  | succ i ih =>
    have split : bs.take (66-8*i) =
        bs.take (58-8*i) ++ (bs.drop (58-8*i)).take 8 := by
      rw [show 66-8*i = 58-8*i+8 by omega,List.take_add]
    specialize ih (by omega)
    rw [split,word_value _ _ (by simp; omega)] at ih
    rw [readLimbs, Limbs.snoc,readLimbs_length,show 66-8*(i+1) = 58-8*i by omega,
      Nat.pow_succ, Nat.mul_assoc,Nat.mul_comm W (wideValue _),Nat.add_assoc,
      Nat.add_comm (W^i * _),← Nat.mul_add]
    exact ih

theorem read_value (x y : w8) (rest : List w8) (len : rest.length = 64) :
    valOf (readLimbs (x::y::rest) 8 ++ [W64 (uint.Z (readShort x y))]) =
      wideValue (x::y::rest) := by
  rw [Limbs.snoc,readLimbs_length]
  have cast (v : w16) : (W64 (uint.Z v)).toNat = v.toNat := by
    simp [W64,uint.Z] <;> omega
  rw [cast,short_value]
  exact (read_prefix _ (by simp [len]) 8 (by decide)).symm

-- Equal-length word lists have unique base-2^64 expansions.
private theorem unique_words (xs ys : List w64) (len : xs.length = ys.length)
    (eq : valOf xs = valOf ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      change x.toNat + W * valOf xs = y.toNat + W * valOf ys at eq
      have hx := x.isLt
      have hy := y.isLt
      unfold W at eq
      have same : x = y := BitVec.eq_of_toNat_eq (by omega)
      rw [same,ih ys (by simpa using len) (by omega)]

-- The high limb detects values at least 2^521. Only the modulus
-- itself remains to reject once the seven unused bits are clear.
theorem canonical_words (ws : List w64) (top : w64) (len : ws.length = 8) :
    (top.toNat ≤ 511 ∧ array.mk 9 (ws ++ [top]) ≠ primeWords) ↔
      valOf (ws ++ [top]) < p := by
  have same : array.mk 9 (ws ++ [top]) = primeWords ↔ valOf (ws ++ [top]) = p := by
    constructor
    · intro h
      change decodeWords (array.mk 9 (ws ++ [top])) = p
      rw [h,parameter_values.1]
    · intro h
      have eq := unique_words (ws ++ [top]) primeWords.arr (by simp [len,primeWords])
        (h.trans parameter_values.1.symm)
      rw [eq]
  have low := Limbs.bound ws
  rw [len] at low
  rw [Ne, same,Limbs.snoc,len]
  unfold p B W at *
  omega

end
end Perennial
