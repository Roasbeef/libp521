import Spec

namespace P521.Spec.Triple

-- Peeling the last byte divides the remaining prefix by 256.
private theorem be_step (w x : Nat) :
    be (w+1) x = (be w (x/256)).push x.toUInt8 := by
  apply Array.ext
  · simp [be]
  intro i hi hj
  by_cases h : i < w
  · rw [Array.getElem_push_lt (by simpa [be] using h)]
    simp only [be,Array.getElem_map,Array.getElem_range,Nat.shiftRight_eq_div_pow]
    rw [Nat.div_div_eq_div_mul,show 256 * 2^(8*(w-1-i)) = 2^(8*(w+1-1-i)) by
      rw [show 8*(w+1-1-i) = 8+8*(w-1-i) by omega,Nat.pow_add,show 2^8 = (256 : Nat) by rfl]]
  · simp [be] at hi
    have eq : i = w := by omega
    subst i
    simp [be,Array.getElem_push]

theorem num_be (w x : Nat) (small : x < 256^w) : num (be w x) = x := by
  induction w generalizing x with
  | zero =>
    have : x = 0 := by simp at small; omega
    subst x
    have empty : be 0 0 = #[] := by apply Array.ext <;> simp [be]
    rw [empty]
    simp [num]
  | succ w ih =>
    rw [be_step,num,Array.foldl_push]
    have lt : x/256 < 256^w := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [Nat.pow_succ] using small
    change num (be w (x/256))*256+x.toUInt8.toNat = x
    rw [ih _ lt,show x.toUInt8.toNat = x%256 by rfl]
    omega

-- In the other direction the width comes from the byte string.
-- Keeping that width preserves every leading zero of the input.
theorem be_num (bs : Bytes) : be bs.size (num bs) = bs := by
  rw [← (show bs.toList.toArray = bs from Array.toArray_toList)]
  generalize bs.toList = xs
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => apply Array.ext <;> simp [be]
  | cons b ys ih =>
    rw [List.reverse_cons]
    let xs := ys.reverse
    let bs := xs.toArray
    rw [show (xs ++ [b]).toArray = bs.push b by apply Array.toList_inj.mp; simp [bs]]
    change be (bs.push b).size (num (bs.push b)) = bs.push b
    change be bs.size (num bs) = bs at ih
    have val : num (bs.push b) = num bs * 256 + b.toNat := by
      rw [num,Array.foldl_push]
      rfl
    have bound : b.toNat < 256 := b.toNat_lt
    rw [Array.size_push,val,be_step,show (num bs * 256 + b.toNat)/256 = num bs by omega,ih]
    congr 1
    apply UInt8.toNat_inj.mp
    change (num bs * 256 + b.toNat)%256 = b.toNat
    omega

end P521.Spec.Triple
