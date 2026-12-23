import ScalarBytes

/-! The verifier works with byte arrays. The shared input format uses
    lists of natural numbers below 256, including any leading zeros. -/
namespace P521.Waystone.ByteLists
open Spec

def octets (xs : List Nat) := ∀ b ∈ xs, b < 256

def unpack (bs : Bytes) : List Nat := bs.toList.map UInt8.toNat

def pack (xs : List Nat) : Bytes := (xs.map Nat.toUInt8).toArray

theorem unpack_octets (bs : Bytes) : octets (unpack bs) := by
  intro b hb
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
  exact u.toNat_lt

theorem pack_unpack (bs : Bytes) : pack (unpack bs) = bs := by
  apply Array.toList_inj.mp
  simp only [pack,unpack,List.toList_toArray,List.map_map]
  exact (List.map_congr_left (g := id) (fun _ _ => UInt8.ofNat_toNat)).trans (List.map_id _)

theorem unpack_pack (xs : List Nat) (h : octets xs) : unpack (pack xs) = xs := by
  simp only [unpack,pack,List.toList_toArray,List.map_map]
  exact (List.map_congr_left (g := id) (fun b hb => Nat.mod_eq_of_lt (h b hb))).trans
    (List.map_id _)

theorem unpack_injective : Function.Injective unpack :=
  Function.LeftInverse.injective pack_unpack

theorem pack_injective {xs ys : List Nat} (hx : octets xs) (hy : octets ys)
    (h : pack xs = pack ys) : xs = ys := by
  rw [← unpack_pack xs hx,h,unpack_pack ys hy]

theorem unpack_length (bs : Bytes) : (unpack bs).length = bs.size := by simp [unpack]

theorem pack_size (xs : List Nat) : (pack xs).size = xs.length := by simp [pack]

theorem unpack_append (a b : Bytes) : unpack (a ++ b) = unpack a ++ unpack b := by
  simp [unpack]

theorem pack_append (a b : List Nat) : pack (a ++ b) = pack a ++ pack b := by
  apply Array.toList_inj.mp
  simp [pack]

theorem unpack_extract (bs : Bytes) (i j : Nat) :
    unpack (bs.extract i j) = ((unpack bs).drop i).take (j-i) := by
  simp only [unpack,Array.toList_extract,List.extract_eq_take_drop,List.map_take,List.map_drop]

theorem unpack_push (bs : Bytes) (b : UInt8) :
    unpack (bs.push b) = unpack bs ++ [b.toNat] := by simp [unpack]

theorem unpack_zeros (n : Nat) :
    unpack (Array.replicate n 0) = List.replicate n 0 := by simp [unpack]

theorem unpack_80 (bs : Bytes) :
    unpack (bs.push 0x80) = unpack bs ++ [128] := unpack_push bs 0x80

theorem unpack_foldl (f : Nat → Nat → Nat) (z : Nat) (bs : Bytes) :
    bs.foldl (fun a b => f a b.toNat) z = (unpack bs).foldl f z := by
  rw [unpack,List.foldl_map,Array.foldl_toList]

theorem num_eq (bs : Bytes) : num bs = (unpack bs).foldl (fun z b => z*256+b) 0 :=
  unpack_foldl _ _ _

def bigEndian : Nat → Nat → List Nat
  | 0, _ => []
  | w+1, x => bigEndian w (x/256) ++ [x%256]

theorem unpack_be (w x : Nat) : unpack (be w x) = bigEndian w x := by
  induction w generalizing x with
  | zero => simp [be,unpack,bigEndian]
  | succ w ih =>
    rw [Triple.be_step,unpack_push,ih,bigEndian]
    rfl

end P521.Waystone.ByteLists
