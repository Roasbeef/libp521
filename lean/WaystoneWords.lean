/-!
Interpret the SHA-256 word operations as operations on natural numbers.
The shifts in the schedule and the rounds all have counts below 32.
For those counts, the machine's reduction of the count modulo 32 is idle.
-/
namespace P521.Waystone.Words

theorem bound (x : UInt32) : x.toNat < 2^32 := x.toNat_lt

theorem word (n : Nat) : n.toUInt32.toNat = n % 2^32 := rfl

theorem add (x y : UInt32) : (x + y).toNat = (x.toNat + y.toNat) % 2^32 :=
  UInt32.toNat_add x y

theorem xor (x y : UInt32) : (x ^^^ y).toNat = x.toNat ^^^ y.toNat :=
  UInt32.toNat_xor x y

theorem band (x y : UInt32) : (x &&& y).toNat = x.toNat &&& y.toNat :=
  UInt32.toNat_and x y

theorem bor (x y : UInt32) : (x ||| y).toNat = x.toNat ||| y.toNat :=
  UInt32.toNat_or x y

theorem inv (x : UInt32) : (~~~x).toNat = 2^32 - 1 - x.toNat :=
  UInt32.toNat_not x

private theorem count (n : Nat) (h : n < 32) : n.toUInt32.toNat % 32 = n := by
  rw [word, Nat.mod_eq_of_lt (show n < 2^32 by omega), Nat.mod_eq_of_lt h]

theorem shr (x : UInt32) (n : Nat) (h : n < 32) :
    (x >>> n.toUInt32).toNat = x.toNat >>> n := by
  rw [UInt32.toNat_shiftRight, count n h]

theorem shl (x : UInt32) (n : Nat) (h : n < 32) :
    (x <<< n.toUInt32).toNat = (x.toNat <<< n) % 2^32 := by
  rw [UInt32.toNat_shiftLeft, count n h]

end P521.Waystone.Words
