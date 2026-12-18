import ScalarBytes

/-! Exact counting, not an idealization of reduction modulo n as uniform.
    The sample space is one fresh, uniform 66-byte oracle answer. -/

namespace P521.Spec.Security

open Triple

set_option exponentiation.threshold 2048

private theorem num_lt (bs : Bytes) : num bs < 256^bs.size := by
  rw [← (show bs.toList.toArray = bs from Array.toArray_toList)]
  generalize bs.toList = xs
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact Nat.zero_lt_one
  | cons b ys ih =>
    let a := ys.reverse.toArray
    rw [List.reverse_cons, show (ys.reverse ++ [b]).toArray = a.push b by
      apply Array.toList_inj.mp; simp [a]]
    rw [Array.size_push, Nat.pow_succ, num, Array.foldl_push]
    change num a * 256 + b.toNat < 256^a.size * 256
    change num a < 256^a.size at ih
    have := b.toNat_lt
    omega

-- This bijection includes strings with leading zeros.
def wideBytes (x : Fin (256^66)) : {bs : Bytes // bs.size = 66} :=
  ⟨be 66 x.val, by simp [be]⟩

def wideIndex (bs : {bs : Bytes // bs.size = 66}) : Fin (256^66) :=
  ⟨num bs.val, by simpa only [bs.property] using num_lt bs.val⟩

theorem wideIndex_bytes (x : Fin (256^66)) : wideIndex (wideBytes x) = x := by
  apply Fin.ext
  exact num_be _ _ x.isLt

theorem wideBytes_index (bs : {bs : Bytes // bs.size = 66}) : wideBytes (wideIndex bs) = bs := by
  apply Subtype.ext
  change be 66 (num bs.val) = bs.val
  simpa only [bs.property] using be_num bs.val

def hits (size : Nat) (test : Nat → Bool) := (List.range size).countP test

private theorem split_hits (d q r : Nat) (test : Nat → Bool) :
    hits (d*q+r) (fun x => test (x%d)) =
      hits (d*q) (fun x => test (x%d)) + hits r (fun x => test (x%d)) := by
  unfold hits
  rw [List.range_add, List.countP_append, List.countP_map]
  simp only [Function.comp_def, Nat.mul_add_mod]

private theorem hits_congr {m : Nat} {a b : Nat → Bool} (h : ∀ i < m, a i = b i) :
    hits m a = hits m b := by
  unfold hits
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  exact congrArg List.length (List.filter_congr (fun i hi => h i (List.mem_range.mp hi)))

theorem residue_hits (m d : Nat) (hd : 0 < d) (test : Nat → Bool) :
    hits m (fun x => test (x%d)) = m/d * hits d test + hits (m%d) test := by
  have mod_hits (r : Nat) (hr : r ≤ d) : hits r (fun x => test (x%d)) = hits r test := by
    apply hits_congr
    intro x hx
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hr)]
  have full (q : Nat) : hits (d*q) (fun x => test (x%d)) = q * hits d test := by
    induction q with
    | zero => simp [hits]
    | succ q ih => rw [Nat.mul_succ, split_hits, ih, mod_hits d (Nat.le_refl _), Nat.succ_mul]
  exact (congrArg (fun k => hits k (fun x => test (x%d))) (Nat.div_add_mod m d).symm).trans
    (by rw [split_hits, full, mod_hits _ (Nat.le_of_lt (Nat.mod_lt _ hd))])

def wideHits (test : Nat → Bool) :=
  hits (256^66) (fun x => test (num (be 66 x) % 2^521 % n))

-- Every 521-bit string has 128 different high-bit prefixes.
theorem wide_hits (test : Nat → Bool) :
    wideHits test = 128 * (2^521/n * hits n test + hits (2^521%n) test) := by
  have eq := residue_hits (256^66) (2^521) (by decide) (fun x => test (x % n))
  rw [show 256^66/2^521 = 128 by decide, show 256^66%2^521 = 0 by decide,
      show hits 0 _ = 0 from rfl, Nat.add_zero, residue_hits _ n (by decide)] at eq
  refine Eq.trans ?_ eq
  apply hits_congr
  intro x hx
  rw [num_be _ _ hx]

private theorem hits_le (m : Nat) (test : Nat → Bool) : hits m test ≤ m := by
  simpa only [hits, List.length_range] using (List.countP_le_length (p := test) (l := List.range m))

-- Divide by n * 256^66. For *any* event, the absolute probability
-- difference is at most (256^66 % n) / 256^66, strictly below 2^(-262).
theorem wide_bias (test : Nat → Bool) :
    n * wideHits test ≤ 256^66 * hits n test + n * (256^66%n) ∧
    256^66 * hits n test ≤ n * wideHits test + n * (256^66%n) ∧
    (256^66%n) * 2^262 < 256^66 := by
  have h := hits_le (2^521%n) test
  have k := hits_le n test
  rw [wide_hits]
  unfold n at *
  omega

end P521.Spec.Security
