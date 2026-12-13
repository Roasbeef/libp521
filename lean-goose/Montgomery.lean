import ScalarOps

namespace Perennial
open P521 P521.Spec Limbs

set_option exponentiation.threshold 2048

-- The inverse of R = 2^576 modulo the order is checked in outer_done.
def montInv : Nat :=
  3456741608341858044226647312734204742178973885991393882627514146021406702243005561891980523351771275216371199276427210526853736535481236138591504083100465013

namespace Mont

def digit (xs : List w64) (j : Nat) := xs[j]?.getD (W64 0)

-- The constant is the negative inverse of the low word of n modulo W.
def factor (xs : List w64) := digit xs 0 * W64 2103001588584519111

-- Each step incorporates one more word of b and divides by W. The
-- multiple of n records all the low words cancelled so far.
def Outer (a b : List w64) (i : Nat) (xs : List w64) : Prop :=
  xs.length = 9 ∧ valOf xs < valOf a + n ∧ valOf xs < 2*n ∧
    ∃ q, W^i * valOf xs = valOf a * valOf (b.take i) + n*q

-- The first loop leaves the carry just above the last updated word.
def Mul (a : List w64) (d : w64) (t : List w64) (j : Nat) (xs : List w64) (c : w64) : Prop :=
  xs.length = 9 ∧ valOf xs + W^j * c.toNat = valOf t + valOf (a.take j) * d.toNat

-- The second loop shifts each output down one word. The word at j-1
-- is stale, and the unread suffix still starts at j.
def Red (a : List w64) (d : w64) (t : List w64) (high m : w64)
    (j : Nat) (xs : List w64) (c : w64) : Prop :=
  xs.length = 9 ∧
    W * valOf (xs.take (j-1)) + W^j * (valOf (xs.drop j) + c.toNat) + W^9 * high.toNat =
      valOf t + valOf a * d.toNat + valOf (orderWords.arr.take j) * m.toNat

theorem outer_zero (a b : List w64) :
    Outer a b 0 (List.replicate 9 (W64 0)) := by
  refine ⟨rfl,?_,by decide,0,?_⟩
  · exact Nat.add_pos_right _ (by decide)
  · rw [Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.one_mul,List.take_zero]
    change 0 = _ * 0
    rw [Nat.mul_zero]

theorem mul_zero (a : List w64) (d : w64) (t : List w64) (hlen : t.length = 9) :
    Mul a d t 0 t (W64 0) := by
  refine ⟨hlen,?_⟩
  simp [valOf,value]

private theorem take_digit {xs : List w64} {j : Nat} (h : j < xs.length) :
    valOf (xs.take (j+1)) = valOf (xs.take j) + W^j * (digit xs j).toNat := by
  rw [List.take_succ_eq_append_getElem h,snoc,List.length_take,Nat.min_eq_left (Nat.le_of_lt h),
    digit,List.getElem?_eq_getElem h]
  rfl

private theorem take_set {xs : List w64} {j : Nat} (h : j < xs.length) (lo : w64) :
    valOf ((xs.set j lo).take (j+1)) = valOf (xs.take j) + W^j * lo.toNat := by
  have len : j < (xs.set j lo).length := by simpa using h
  rw [List.take_succ_eq_append_getElem len,List.getElem_set_self len,
    List.take_set_of_le (Nat.le_refl _),snoc,List.length_take,Nat.min_eq_left (Nat.le_of_lt h)]

private theorem drop_digit {xs : List w64} {j : Nat} (h : j < xs.length) :
    valOf (xs.drop j) = (digit xs j).toNat + W * valOf (xs.drop (j+1)) := by
  rw [List.drop_eq_getElem_cons h,digit,List.getElem?_eq_getElem h]
  rfl

private theorem set_digit {xs : List w64} {j : Nat} (h : j < xs.length) (lo : w64) :
    valOf (xs.set j lo) + W^j * (digit xs j).toNat = valOf xs + W^j * lo.toNat := by
  induction xs generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    cases j with
    | zero =>
      change lo.toNat + W * valOf xs + W^0 * x.toNat = x.toNat + W * valOf xs + W^0 * lo.toNat
      rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul]
      omega
    | succ j =>
      change x.toNat + W * valOf (xs.set j lo) + W^(j+1) * (digit xs j).toNat =
        x.toNat + W * valOf xs + W^(j+1) * lo.toNat
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc,Nat.add_assoc,Nat.add_assoc,
        ← Nat.mul_add,← Nat.mul_add,ih (by simpa using h)]

variable {a b t xs : List w64} {d m high c hi lo : w64} {i j : Nat}

theorem mul_step (ha : a.length = 9) (hj : j < 9) (hmul : Mul a d t j xs c)
    (hmac : lo.toNat + 2^64 * hi.toNat =
      (digit a j).toNat*d.toNat + (digit xs j).toNat + c.toNat) :
    Mul a d t (j+1) (xs.set j lo) hi := by
  obtain ⟨len,eq⟩ := hmul
  refine ⟨by simp [len],?_⟩
  have hs := set_digit (xs := xs) (j := j) (by omega) lo
  rw [take_digit (xs := a) (j := j) (by omega),Nat.pow_succ]
  grind

-- A multiple of the low word of n cancels the low word of xs.
private theorem cancel (x u v : Nat) (inverse : (u*v+1) % W = 0) :
    (u * (x*v % W) + x) % W = 0 := by
  rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,
    show u * (x*v) + x = (u*v+1)*x by grind,
    ← Nat.mod_mul_mod,inverse,Nat.zero_mul,Nat.zero_mod]

theorem red_one (ha : a.length = 9) (hmul : Mul a d t 9 xs high)
    (hmac : lo.toNat + 2^64 * hi.toNat = (digit orderWords.arr 0).toNat *
      (factor xs).toNat + (digit xs 0).toNat + (W64 0).toNat) :
    Red a d t high (factor xs) 1 xs hi := by
  obtain ⟨len,eq⟩ := hmul
  refine ⟨len,?_⟩
  have zero : lo.toNat = 0 := by
    rw [← Nat.mod_eq_of_lt lo.isLt,← Nat.add_mul_mod_self_left _ _ hi.toNat,hmac,
      show (W64 0).toNat = 0 by decide,Nat.add_zero,factor,BitVec.toNat_mul]
    exact cancel _ _ _ (by decide)
  rw [zero,Nat.zero_add,show (W64 0).toNat = 0 by decide,Nat.add_zero] at hmac
  rw [List.take_of_length_le (show a.length ≤ 9 by omega),show valOf xs = valOf (xs.drop 0) by rfl,
    drop_digit (j := 0) (by omega)] at eq
  rw [show valOf (xs.take (1-1)) = 0 by rfl,Nat.mul_zero,Nat.zero_add,Nat.pow_one,
    show valOf (orderWords.arr.take 1) = (digit orderWords.arr 0).toNat by rfl]
  rw [Nat.mul_add W]
  rw [Nat.zero_add] at eq
  unfold W at *
  omega

theorem red_step (hpos : 0 < j) (hj : j < 9) (hred : Red a d t high m j xs c)
    (hmac : lo.toNat + 2^64 * hi.toNat =
      (digit orderWords.arr j).toNat * m.toNat + (digit xs j).toNat + c.toNat) :
    Red a d t high m (j+1) (xs.set (j-1) lo) hi := by
  obtain ⟨len,eq⟩ := hred
  refine ⟨by simp [len],?_⟩
  rw [drop_digit (xs := xs) (j := j) (by omega)] at eq
  rw [show j+1-1 = j-1+1 by omega,take_set (by omega),List.drop_set_of_lt (by omega),
    take_digit (xs := orderWords.arr) (j := j) (by change _ < 9; omega),Nat.pow_succ]
  have shift : W * W^(j-1) = W^j := by rw [← Nat.pow_succ',show (j-1).succ = j by omega]
  rw [Nat.mul_add W,← Nat.mul_assoc W (W^(j-1)),shift]
  grind

-- The numerator is less than W times the original bound. This also
-- rules out overflow when the loop combines the two high carries.
private theorem numerator_bound (t a : Nat) (d m : w64) (h : t < a+n) :
    t + a*d.toNat + n*m.toNat < W*(a+n) := by
  have hd := Nat.mul_le_mul_left a (Nat.le_pred_of_lt d.isLt)
  have hm := Nat.mul_le_mul_left n (Nat.le_pred_of_lt m.isLt)
  simp only [Nat.pred_eq_sub_one] at hd hm
  unfold W n at *
  omega

theorem outer_step (hb : b.length = 9) (hx : valOf a < n) (hi : i < 9)
    (houter : Outer a b i t) (hred : Red a (digit b i) t high m 9 xs c) :
    Outer a b (i+1) (xs.set 8 (high+c)) := by
  obtain ⟨_,small,_,q,hq⟩ := houter
  obtain ⟨len,eq⟩ := hred
  have ord : valOf orderWords.arr = n := parameter_values.2.1
  rw [List.take_of_length_le (show orderWords.arr.length ≤ 9 by decide),ord,
    List.drop_eq_nil_of_le (show xs.length ≤ 9 by omega),show valOf [] = 0 by rfl,Nat.zero_add,
    show 9-1 = 8 by rfl] at eq
  have bound := numerator_bound _ _ (digit b i) m small
  rw [← eq] at bound
  have fits : high.toNat + c.toNat < 2^64 := by
    unfold W n at *
    omega
  have result : W * valOf (xs.set 8 (high+c)) =
      valOf t + valOf a * (digit b i).toNat + n*m.toNat := by
    have full : (xs.set 8 (high+c)).take (8+1) = xs.set 8 (high+c) :=
      List.take_of_length_le (by simp [len])
    rw [← full,take_set (by omega),BitVec.toNat_add,Nat.mod_eq_of_lt fits]
    unfold W at *
    omega
  have size : valOf (xs.set 8 (high+c)) < valOf a + n := by
    apply Nat.lt_of_mul_lt_mul_left (a := W)
    rw [result,← eq]
    exact bound
  refine ⟨by simp [len],size,by omega,q + W^i*m.toNat,?_⟩
  rw [Nat.pow_succ,Nat.mul_assoc,result,take_digit (by omega)]
  grind

theorem outer_done (hb : b.length = 9) (houter : Outer a b 9 t) :
    let d := Limbs.sub t orderWords.arr (W64 0)
    let z := if d.2 = 0 then d.1 else t
    z.length = 9 ∧ valOf z = valOf a * valOf b * montInv % n := by
  obtain ⟨len,_,small,q,hq⟩ := houter
  rw [List.take_of_length_le (show b.length ≤ 9 by omega)] at hq
  have inverse : W^9 * montInv % n = 1 := by decide +kernel
  have residue : valOf t % n = valOf a * valOf b * montInv % n := by
    calc
      valOf t % n = valOf t * (W^9 * montInv % n) % n := by rw [inverse,Nat.mul_one]
      _ = W^9 * valOf t * montInv % n := by rw [Nat.mul_mod_mod]; ac_rfl
      _ = _ := by rw [hq,Nat.add_mul,Nat.mul_assoc n,Nat.add_mul_mod_self_left]

  -- A borrow keeps t. Otherwise the difference already lies below n.
  let d := Limbs.sub t orderWords.arr (W64 0)
  obtain ⟨dlen,diff⟩ := sub_eq t orderWords.arr (W64 0) (by rw [len]; rfl) (by decide)
  have ord : valOf orderWords.arr = n := parameter_values.2.1
  rw [len,show (W64 0).toNat = 0 by decide,ord,Nat.add_zero] at diff
  have bd := bound d.1
  rw [dlen,len] at bd
  change valOf d.1 + n = valOf t + W^9 * d.2.toNat at diff
  dsimp only
  rw [← residue]
  rcases sub_bit t orderWords.arr len (by rfl) with h | h
  · rw [ite_eq_left h]
    rw [show d.2 = 0 from h,show (0 : w64).toNat = 0 by decide,Nat.mul_zero,Nat.add_zero] at diff
    refine ⟨dlen.trans len,?_⟩
    rw [← diff,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · rw [h,ite_eq_right (by decide)]
    rw [show d.2 = 1 from h,show (1 : w64).toNat = 1 by decide,Nat.mul_one] at diff
    exact ⟨len,(Nat.mod_eq_of_lt (by omega)).symm⟩

end Mont
end Perennial
