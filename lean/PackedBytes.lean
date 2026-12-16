import ScalarBytes

namespace P521.Spec

set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

-- The Go node retains SEC bytes. Only the transcript packs the parity.
def packSEC (pk : Bytes) : Bytes :=
  match pk.toList with
  | tag :: x :: xs => ((x ||| ((tag &&& 1) <<< 7)) :: xs).toArray
  | _ => #[]

theorem num_cons (b : UInt8) (xs : List UInt8) :
    num (b :: xs).toArray = b.toNat * 256^xs.length + num xs.toArray := by
  simp only [num, ← Array.foldl_toList, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  suffices ∀ z : Nat, xs.foldl (fun n a => n*256+a.toNat) z =
      z * 256^xs.length + xs.foldl (fun n a => n*256+a.toNat) 0 from this _
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro z
    simp only [List.foldl_cons,List.length_cons]
    rw [ih (z*256+a.toNat),ih (0*256+a.toNat), Nat.add_mul,
      Nat.pow_succ]
    simp [Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm]

theorem num_tail_bound (xs : List UInt8) : num xs.toArray < 256^xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [num_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 256]
    have lt := Nat.mul_le_mul_right (256^xs.length) (show a.toNat ≤ 255 by have := a.toNat_lt; omega)
    omega

theorem packSEC_eq (q : J) (small : q.x < p) :
    packSEC (#[2+(q.y%2).toUInt8] ++ be 66 q.x) = pack q := by
  have val := Triple.num_be 66 q.x (Nat.lt_trans small (by decide))
  have len : (be 66 q.x).toList.length = 66 := by simp [be]
  rw [← (show (be 66 q.x).toList.toArray = be 66 q.x from Array.toArray_toList)] at val
  simp only [packSEC,Array.toList_append,List.singleton_append]
  generalize (be 66 q.x).toList = xs at val len ⊢
  match xs with
  | [] => contradiction
  | b :: xs =>
    simp only [List.length_cons] at len
    have l : xs.length = 65 := by omega
    rw [num_cons,l] at val
    have bit : b.toNat < 2 := by
      have : p < 2^521 := by decide
      omega
    have hi : (b ||| ((2+(q.y%2).toUInt8) &&& 1) <<< 7).toNat =
        b.toNat + q.y%2*128 := by
      have h : b = 0 ∨ b = 1 := by
        have : b.toNat = 0 ∨ b.toNat = 1 := by omega
        exact this.imp UInt8.toNat_inj.mp UInt8.toNat_inj.mp
      rcases h with rfl | rfl <;> rcases (show q.y%2 = 0 ∨ q.y%2 = 1 by omega) with z | z <;> rw [z] <;> decide
    dsimp only
    rw [← Triple.be_num (((b ||| ((2+(q.y%2).toUInt8) &&& 1) <<< 7) :: xs).toArray),
      num_cons,hi,List.size_toArray,List.length_cons,l,pack]
    rw [Nat.add_mul, Nat.mul_assoc (q.y%2), show 128 * 256^65 = 2^527 by decide, Nat.add_right_comm, val]

end P521.Spec
