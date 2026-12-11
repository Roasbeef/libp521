import Parameters

namespace Perennial.Limbs
open P521

-- Retain the final carry so the invariant covers overflow as well.
def valOf (xs : List w64) := value (xs.map BitVec.toNat)

def add : List w64 → List w64 → w64 → List w64 × w64
  | x::xs, y::ys, c =>
    let tail := add xs ys (carry64 x y c)
    ((x+y+c) :: tail.1, tail.2)
  | _, _, c => ([],c)

def sub : List w64 → List w64 → w64 → List w64 × w64
  | x::xs, y::ys, c =>
    let tail := sub xs ys (borrow64 x y c)
    ((x-y-c) :: tail.1, tail.2)
  | _, _, c => ([],c)

theorem bound (xs : List w64) : valOf xs < W^xs.length := by
  induction xs with
  | nil => simp [valOf,value]
  | cons x xs ih =>
    have hx := x.isLt
    rw [List.length_cons,Nat.pow_succ']
    unfold valOf at *
    simp only [List.map_cons,value,W] at *
    omega

theorem add_eq (xs ys : List w64) (c : w64) (len : xs.length = ys.length)
    (hc : c.toNat ≤ 1) :
    (add xs ys c).1.length = xs.length ∧
    valOf (add xs ys c).1 + W^xs.length * (add xs ys c).2.toNat =
      valOf xs + valOf ys + c.toNat := by
  induction xs generalizing ys c with
  | nil => cases ys <;> simp_all [add,valOf,value]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have hx := x.isLt
      have hy := y.isLt
      have carry := carry64_nat x y c hc
      obtain ⟨size,eq⟩ := ih ys (carry64 x y c) (by simpa using len) (by omega)
      refine ⟨by simp [add,size],?_⟩
      rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
      unfold valOf at *
      simp only [add,List.map_cons,value,W,BitVec.toNat_add] at *
      omega

theorem sub_eq (xs ys : List w64) (c : w64) (len : xs.length = ys.length)
    (hc : c.toNat ≤ 1) :
    (sub xs ys c).1.length = xs.length ∧
    valOf (sub xs ys c).1 + valOf ys + c.toNat =
      valOf xs + W^xs.length * (sub xs ys c).2.toNat := by
  induction xs generalizing ys c with
  | nil => cases ys <;> simp_all [sub,valOf,value]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have hx := x.isLt
      have hb := borrow64_nat x y c hc
      have hy := y.isLt
      have hd := (x-y-c).isLt
      obtain ⟨size,eq⟩ := ih ys (borrow64 x y c) (by simpa using len) (by omega)
      refine ⟨by simp [sub,size],?_⟩
      rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
      unfold valOf at *
      simp only [sub,List.map_cons,value,W] at *
      omega


set_option exponentiation.threshold 2048

private theorem snoc (xs : List w64) (v : w64) :
    valOf (xs ++ [v]) = valOf xs + W^xs.length * v.toNat := by
  induction xs with
  | nil => simp [valOf,value]
  | cons x xs ih =>
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc]
    unfold valOf at *
    simp only [List.cons_append,List.map_cons,value,ih,Nat.mul_add,Nat.add_assoc]

private theorem zeros (n : Nat) : valOf (List.replicate n (W64 0)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold valOf at *
    simp only [List.replicate_succ,List.map_cons,value,ih,Nat.mul_zero,Nat.add_zero]
    rfl

-- Only the low nine bits of the final word survive the reduction.
def finish (zs : List w64) : List w64 :=
  let top := zs[8]?.getD 0
  let masked := zs.take 8 ++ [top &&& W64 511]
  let undo := BitVec.ofNat 64 (correction top.toNat)
  (sub masked (List.replicate 9 (W64 0)) undo).1

theorem finish_eq (zs : List w64) (hlen : zs.length = 9)
    (s : Nat) (hs : s < 2*p) (hz : valOf zs = s+1) :
    (finish zs).length = 9 ∧ valOf (finish zs) = s%p := by
  have inside : 8 < zs.length := by omega
  let top := zs[8]
  let low := zs.take 8
  let masked := low ++ [top &&& W64 511]
  have size : low.length = 8 := by simp [low,hlen]
  have width : masked.length = 9 := by simp [masked,size]
  have decomp : low ++ [top] = zs := by
    have h := List.take_append_drop 8 zs
    rw [List.drop_eq_getElem_cons inside,List.drop_eq_nil_of_le (by omega)] at h
    exact h
  have hv := snoc low top
  rw [decomp,hz,size] at hv
  have hl := bound low
  rw [size] at hl
  have split : top.toNat = (s+1) / 2^512 := by unfold W at *; omega
  have hm : valOf masked = (s+1)%B := by
    rw [snoc,size,BitVec.toNat_and,show (W64 511).toNat = 2^9-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    unfold W B at *
    omega
  let u := BitVec.ofNat 64 (correction top.toNat)
  have small : correction top.toNat ≤ 1 := Nat.sub_le _ _
  have hu : u.toNat = correction top.toNat := Nat.mod_eq_of_lt (by omega)
  obtain ⟨length,eq⟩ := sub_eq masked (List.replicate 9 (W64 0)) u
    (by simp [width]) (by omega)
  have hr := bound (sub masked (List.replicate 9 (W64 0)) u).1
  rw [width] at length
  rw [length] at hr
  rw [width,zeros,hm,hu,split] at eq
  unfold finish
  rw [List.getElem?_eq_getElem inside,Option.getD_some]
  refine ⟨length,?_⟩
  change valOf (sub masked (List.replicate 9 (W64 0)) u).1 = _
  rw [← P521.finish_eq s hs]
  unfold P521.finish correction W p B at *
  rw [Nat.div_div_eq_div_mul] at eq ⊢
  by_cases h : s < 2^521-1 <;> omega

theorem field_add (xs ys : List w64) (hx : xs.length = 9) (hy : ys.length = 9)
    (ha : valOf xs < p) (hb : valOf ys ≤ p) :
    let zs := (add xs ys (W64 1)).1
    (finish zs).length = 9 ∧ valOf (finish zs) = (valOf xs + valOf ys)%p := by
  obtain ⟨len,eq⟩ := add_eq xs ys (W64 1) (by omega) (by decide)
  rw [hx] at len
  rw [hx,show (W64 1).toNat = 1 by decide] at eq
  apply finish_eq _ len _ (by omega)
  unfold W p B at *
  omega

open P521.Spec

def choose (a b : List w64) (bit : w64) :=
  List.zipWith (fun x y => x ^^^ ((x ^^^ y) &&& (W64 0 - bit))) a b

theorem choose_eq (a b : List w64) (bit : w64)
    (len : a.length = b.length) (h : bit = 0 ∨ bit = 1) :
    choose a b bit = if bit = 0 then a else b := by
  unfold choose
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      rw [List.zipWith_cons_cons,choose_word x y bit h,ih ys (by simpa using len)]
      split <;> rfl

-- The subtraction is tentative. A borrow selects the unreduced sum.
def scalarAdd (xs ys : List w64) :=
  let z := (add xs ys (W64 0)).1
  let d := sub z orderWords.arr (W64 0)
  choose d.1 z d.2

-- The sum bound also permits negation of zero, where the first operand
-- is exactly the order and the second operand is zero.
theorem scalar_add (xs ys : List w64) (hx : xs.length = 9) (hy : ys.length = 9)
    (hs : valOf xs + valOf ys < 2*n) :
    (scalarAdd xs ys).length = 9 ∧
    valOf (scalarAdd xs ys) = (valOf xs + valOf ys)%n := by
  let z := (add xs ys (W64 0)).1
  let d := sub z orderWords.arr (W64 0)
  have zero : (W64 0).toNat = 0 := by decide
  obtain ⟨len,eq⟩ := add_eq xs ys (W64 0) (by omega) (by decide)
  rw [hx] at len
  rw [hx,zero] at eq
  have zlen : z.length = 9 := len
  have sum : valOf z = valOf xs + valOf ys := by
    unfold z
    unfold n P521.W at *
    omega
  obtain ⟨dlen,diff⟩ := sub_eq z orderWords.arr (W64 0)
    (by rw [zlen]; rfl) (by decide)
  have order : valOf orderWords.arr = n := parameter_values.2.1
  rw [zlen,zero,order,sum] at diff
  have bd := bound d.1
  rw [dlen,zlen] at bd
  change valOf d.1 + n + 0 = _ + P521.W^9 * d.2.toNat at diff
  have cases : d.2 = 0 ∨ d.2 = 1 := by
    unfold n P521.W at *
    have small : d.2.toNat = 0 ∨ d.2.toNat = 1 := by omega
    rcases small with h | h
    · left
      exact BitVec.eq_of_toNat_eq h
    · right
      exact BitVec.eq_of_toNat_eq h
  change (choose d.1 z d.2).length = 9 ∧ valOf (choose d.1 z d.2) = _
  rw [choose_eq _ _ _ dlen cases]
  rcases cases with h | h
  · rw [h,ite_eq_left rfl]
    rw [h] at diff
    refine ⟨dlen.trans zlen,?_⟩
    simp only [show (0 : w64).toNat = 0 by decide,Nat.mul_zero,Nat.add_zero] at diff
    rw [← diff,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · rw [h,ite_eq_right (by decide),sum]
    rw [h] at diff
    refine ⟨zlen,Nat.mod_eq_of_lt ?_ |>.symm⟩
    simp only [show (1 : w64).toNat = 1 by decide,Nat.mul_one] at diff
    omega

-- When the input is zero the difference is n, so adding zero still
-- has to run the final conditional subtraction.
def scalarNeg (xs : List w64) :=
  let d := (sub orderWords.arr xs (W64 0)).1
  scalarAdd d (List.replicate 9 (W64 0))

theorem from_order (xs : List w64) (len : xs.length = 9) (hx : valOf xs < n) :
    let d := (sub orderWords.arr xs (W64 0)).1
    d.length = 9 ∧ valOf d = n-valOf xs := by
  have size : orderWords.arr.length = 9 := rfl
  have order : valOf orderWords.arr = n := parameter_values.2.1
  obtain ⟨hlen,heq⟩ := sub_eq orderWords.arr xs (W64 0) (size.trans len.symm) (by decide)
  rw [size] at hlen
  rw [size,order,show (W64 0).toNat = 0 by decide] at heq
  have hb := bound (sub orderWords.arr xs (W64 0)).1
  rw [hlen] at hb
  have value : valOf (sub orderWords.arr xs (W64 0)).1 = n-valOf xs := by
    unfold W at hb heq
    omega
  exact ⟨hlen,value⟩

theorem scalar_neg (xs : List w64) (len : xs.length = 9) (hx : valOf xs < n) :
    (scalarNeg xs).length = 9 ∧ valOf (scalarNeg xs) = (n-valOf xs)%n := by
  obtain ⟨hlen,value⟩ := from_order xs len hx
  have ans := scalar_add _ (List.replicate 9 (W64 0)) hlen (by simp)
    (by rw [value,zeros]; omega)
  rw [value,zeros,Nat.add_zero] at ans
  exact ans

end Perennial.Limbs
