import PointModel

namespace P521.Spec.Triple.Tangent
abbrev Word := BitVec 64

def mask (zs : List Word) : Word :=
  let nz := zs.foldl (· ||| ·) 0
  1 ^^^ ((nz ||| -nz) >>> 63)

def decode (zs : List Word) : Nat := value (zs.map BitVec.toNat)

private theorem fold_zero (zs : List Word) (a : Word) :
    zs.foldl (· ||| ·) a = 0 ↔ a = 0 ∧ decode zs = 0 := by
  induction zs generalizing a with
  | nil => simp [decode,value]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,show a ||| x = 0 ↔ a = 0 ∧ x = 0 from BitVec.or_eq_zero_iff]
    change (a = 0 ∧ x = 0) ∧ decode xs = 0 ↔ a = 0 ∧ x.toNat + W * decode xs = 0
    simp [W,and_assoc,BitVec.toNat_eq] <;> omega

private theorem high (nz : Word) (hne : nz ≠ 0) : ((nz ||| -nz) >>> 63) = 1 := by
  have bound := (nz ||| -nz).isLt
  have lo : nz.toNat ≤ nz.toNat ||| (-nz).toNat := Nat.left_le_or
  have hi : (-nz).toNat ≤ nz.toNat ||| (-nz).toNat := Nat.right_le_or
  have pos : nz.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_or]
  rw [BitVec.toNat_or] at bound
  have ne := BitVec.toNat_neg nz
  have hn := nz.isLt
  change _ = 1
  omega

theorem mask_correct (zs : List Word) :
    mask zs = if decode zs = 0 then 1 else 0 := by
  have h : zs.foldl (· ||| ·) (0 : Word) = 0 ↔ decode zs = 0 := by
    simp only [fold_zero,true_and]
  unfold mask
  dsimp only
  split
  · rename_i hz
    rw [h.mpr hz]
    decide
  · rename_i hn
    rw [high _ (mt h.mp hn)]
    decide

-- A zero input Z forces the raw output Y to zero before the low-word OR.
theorem repair_correct (a : Triple) (zs : List Word) (lo : Word) (ys : List Word)
    (hz : decode zs = a.z) (hy : decode (lo :: ys) = a.rawDoubles.y) :
    decode ((lo ||| mask zs) :: ys) = a.fourDoubles.y := by
  rw [mask_correct,hz]
  by_cases z : a.z = 0
  · rw [fourDoubles_infinity _ z,ite_eq_left z]
    rw [rawDoubles_infinity _ z] at hy
    change lo.toNat + W * decode ys = 0 at hy
    have eq : lo = 0 := BitVec.eq_of_toNat_eq (by change lo.toNat = 0; omega)
    change (lo ||| 1).toNat + W * decode ys = 1
    rw [eq]
    change 1 + W * decode ys = 1
    omega
  · rw [ite_eq_right z,show lo ||| 0 = lo from BitVec.or_zero,hy]
    simp [fourDoubles,z]
end P521.Spec.Triple.Tangent
