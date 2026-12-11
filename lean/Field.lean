import Std

namespace P521

set_option exponentiation.threshold 2048

abbrev B : Nat := 2^521
abbrev p : Nat := B - 1
abbrev W : Nat := 2^64

def correction (top : Nat) := 1 - top / 512

def finish (s : Nat) :=
  (s + 1) % B - correction ((s + 1) / 2^512)

theorem finish_eq (s : Nat) (h : s < 2*p) : finish s = s % p := by
  unfold finish correction p B at *
  rw [Nat.div_div_eq_div_mul]
  by_cases hs : s < 2^521 - 1 <;> omega

theorem add_eq (a b : Nat) (ha : a < p) (hb : b ≤ p) :
    finish (a+b) = (a+b) % p := by
  apply finish_eq
  omega

theorem sub_eq (a b : Nat) (ha : a < p) (hb : b < p) :
    finish (a+(p-b)) = (a+p-b) % p := by
  rw [add_eq a _ ha (Nat.sub_le _ _), Nat.add_sub_assoc (Nat.le_of_lt hb)]

def reduce (x : Nat) := finish (x % B + x / B)

theorem reduce_eq (x : Nat) (hx : x < p*p) : reduce x = x % p := by
  unfold reduce
  rw [finish_eq] <;> unfold p B at * <;> omega

theorem mul_eq (a b : Nat) (ha : a < p) (hb : b < p) :
    reduce (a*b) = a*b % p :=
  reduce_eq _ (Nat.mul_lt_mul_of_lt_of_lt ha hb)

theorem square_eq (a : Nat) (ha : a < p) :
    reduce (a*a) = a*a % p := mul_eq a a ha ha

theorem mac_bound (a b t c : Nat) (ha : a < W) (hb : b < W)
    (ht : t < W) (hc : c < W) : a*b+t+c < W*W := by
  have := Nat.mul_le_mul (show a ≤ W-1 by omega) (show b ≤ W-1 by omega)
  unfold W at *
  omega

def mac (a b t c : Nat) : Nat × Nat :=
  let lo := a*b % W
  let hi := a*b / W
  (hi + (lo+t)/W + ( (lo+t)%W+c )/W, ((lo+t)%W+c)%W)

theorem mac_eq (a b t c : Nat) :
    (mac a b t c).2 + W * (mac a b t c).1 = a*b+t+c := by
  simp only [mac, W]
  omega

end P521

namespace P521

theorem correction_word (top : BitVec 64) (h : top.toNat < 1024) :
    (1#64 - (top >>> 9#64)) = BitVec.ofNat 64 (correction top.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, Nat.shiftRight_eq_div_pow, correction]
  omega

end P521

namespace P521

-- Each row takes the suffix of the accumulator above the words already emitted.
def value : List Nat → Nat
  | [] => 0
  | a :: as => a + W * value as

def row (a : Nat) : List Nat → Nat → Nat → Nat
  | [], t, c => t + c
  | b :: bs, t, c =>
    let z := mac a b (t % W) c
    z.2 + W * row a bs (t / W) z.1

theorem row_eq (a : Nat) (bs : List Nat) (t c : Nat) :
    row a bs t c = a * value bs + t + c := by
  induction bs generalizing t c with
  | nil => simp [row, value]
  | cons b bs ih =>
    simp only [row, value, ih]
    have hm := mac_eq a b (t % W) c
    have ht := Nat.mod_add_div t W
    grind

def product : List Nat → List Nat → Nat → Nat
  | [], _, t => t
  | a :: as, bs, t =>
    let z := row a bs t 0
    z % W + W * product as bs (z / W)

theorem product_eq (as bs : List Nat) (t : Nat) :
    product as bs t = value as * value bs + t := by
  induction as generalizing t with
  | nil => simp [product, value]
  | cons a as ih =>
    simp only [product, value, ih, row_eq, Nat.add_zero]
    have ht := Nat.mod_add_div (a * value bs + t) W
    grind

theorem field_product (as bs : List Nat) (ha : value as < p) (hb : value bs < p) :
    reduce (product as bs 0) = value as * value bs % p := by
  rw [product_eq, Nat.add_zero, mul_eq _ _ ha hb]

-- Moving to the next diagonal shifts both indices by one.
def diagonal : List Nat → Nat
  | [] => 0
  | a :: as => a*a + W*W*diagonal as

def cross : List Nat → Nat
  | [] => 0
  | a :: as => W * row a as 0 0 + W*W*cross as

theorem square_split (as : List Nat) :
    2 * cross as + diagonal as = value as * value as := by
  induction as with
  | nil => simp [cross, diagonal, value]
  | cons a as ih =>
    simp only [cross, diagonal, value, row_eq, Nat.add_zero]
    grind

theorem field_square (as : List Nat) (ha : value as < p) :
    reduce (2 * cross as + diagonal as) = value as * value as % p := by
  rw [square_split, square_eq _ ha]

end P521

namespace P521

-- Appending n bits squares the accumulator n times and multiplies by the suffix.
inductive Chain where
  | input
  | append (base : Chain) (n : Nat) (suffix : Chain)

def Chain.exponent : Chain → Nat
  | .input => 1
  | .append a n b => a.exponent * 2^n + b.exponent

def Chain.eval (x : Nat) : Chain → Nat
  | .input => x % p
  | .append a n b => ((a.eval x)^(2^n) * b.eval x) % p

theorem Chain.eval_eq (c : Chain) (x : Nat) : c.eval x = x^c.exponent % p := by
  induction c with
  | input => simp [eval, exponent]
  | append a n b ia ib =>
    rw [eval, exponent, ia, ib, Nat.pow_add, Nat.pow_mul, Nat.mul_mod_mod,
      Nat.mul_mod _ (x^b.exponent), ← Nat.pow_mod, ← Nat.mul_mod]

def invChain : Chain :=
  let x := Chain.input
  let x2 := x.append 1 x
  let x4 := x2.append 2 x2
  let z := [4, 8, 16, 32, 64, 128, 256].foldl (fun a n => a.append n a) x4
  (((z.append 4 x4).append 2 x2).append 1 x).append 2 x

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096
theorem inv_exponent : invChain.exponent = p-2 := by decide

theorem inv_eq (x : Nat) : invChain.eval x = x^(p-2) % p := by
  rw [Chain.eval_eq, inv_exponent]

theorem inverse_of_fermat (x : Nat) (h : x^(p-1) % p = 1) :
    x * invChain.eval x % p = 1 := by
  rw [inv_eq, Nat.mul_mod_mod, Nat.mul_comm, ← Nat.pow_succ,
    show (p-2).succ = p-1 by decide, h]

end P521

namespace P521

set_option exponentiation.threshold 2048

-- Every adjacent pair supplies one word of the high half.
theorem high_word (t : Nat) :
    (t / 512) % W = (t % W) / 512 + ((t / W) % 512) * 2^55 := by
  unfold W
  omega

theorem high_top (t : Nat) (h : t < p*p) :
    t / B / W^8 = (t / W^16 % W) / 512 := by
  unfold p B W at *
  omega

theorem correction_bound (s : Nat) (h : s < 2*p) :
    (s+1) / 2^512 < 1024 ∧ correction ((s+1) / 2^512) ≤ (s+1) % B := by
  unfold correction p B at *
  rw [Nat.div_div_eq_div_mul]
  omega

end P521
