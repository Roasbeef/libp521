import WaystoneNaturalHash
import WaystoneByteLists
import WaystoneWire

/-!
Use lists of natural numbers for both bytes and words. Each input byte
comes from a UInt8. The four-byte schedule reads and the big-endian
writes use the same codecs as the wire relation.
-/
namespace P521.Waystone.ListHash
open Spec ByteLists Refinement

def loop (lo hi : Nat) (step : List Nat → Nat → List Nat) (init : List Nat) : List Nat :=
  (List.range' lo (hi - lo)).foldl step init

noncomputable def encode : Nat → Nat → List Nat :=
  WaystoneWire.bigEndian id Nat.div Nat.mod [] (fun x => [x]) List.append

def decode : List Nat → Nat :=
  WaystoneWire.readInt id Nat.add Nat.mul List.foldl

noncomputable def digest : List Nat → List Nat :=
  WaystoneHash.digest id Nat.add Nat.sub Nat.mul Nat.div Nat.mod
    (· % 2^32) id (fun x y => (x+y) % 2^32) (· ^^^ ·) (· &&& ·) (· ||| ·)
    (fun x => 2^32 - 1 - x) (· >>> ·) (fun x n => (x <<< n) % 2^32)
    List.length [] List.append List.replicate
    (fun b i j => (b.drop i).take (j-i)) decode encode [] (fun a x => a ++ [x])
    (fun a i => a[i]!) (fun n f => (List.range n).map f) List.zipWith List.foldl loop

theorem encode_eq (w x : Nat) : encode w x = unpack (be w x) := by
  rw [unpack_be]
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    change encode w (x/256) ++ [x%256] = _
    rw [ih, bigEndian]

theorem decode_eq (bs : Bytes) : decode (unpack bs) = num bs := (num_eq bs).symm

private theorem loop_eq (lo hi : Nat)
    (f : List Nat → Nat → List Nat) (g : Array Nat → Nat → Array Nat)
    (a : List Nat) (b : Array Nat) (seed : a = b.toList)
    (step : ∀ s i, f s.toList i = (g s i).toList) :
    loop lo hi f a = (hashNatLoop lo hi g b).toList := by
  subst a
  unfold loop hashNatLoop
  rw [show [lo:hi].size = hi - lo by simp [Std.Legacy.Range.size]]
  exact List.foldl_hom Array.toList step

private theorem extend_eq (w : Array Nat) (i : Nat) :
    WaystoneHash.extend id Nat.sub (fun x y => (x+y) % 2^32) (· ^^^ ·) (· ||| ·)
      (· >>> ·) (fun x n => (x <<< n) % 2^32)
      (fun a x => a ++ [x]) (fun a j => a[j]!) w.toList i =
    (WaystoneHash.extend id Nat.sub (fun x y => (x+y) % 2^32) (· ^^^ ·) (· ||| ·)
      (· >>> ·) (fun x n => (x <<< n) % 2^32)
      Array.push (fun a j => a[j]!) w i).toList := by
  simp only [WaystoneHash.extend, Array.toList_push, Array.getElem!_toList]

private theorem round_eq (k w v : Array Nat) (i : Nat) :
    WaystoneHash.round id Nat.sub (fun x y => (x+y) % 2^32)
      (· ^^^ ·) (· &&& ·) (· ||| ·) (fun x => 2^32 - 1 - x)
      (· >>> ·) (fun x n => (x <<< n) % 2^32) [] (fun a x => a ++ [x]) (fun a j => a[j]!)
      k.toList w.toList v.toList i =
    (WaystoneHash.round id Nat.sub (fun x y => (x+y) % 2^32)
      (· ^^^ ·) (· &&& ·) (· ||| ·) (fun x => 2^32 - 1 - x)
      (· >>> ·) (fun x n => (x <<< n) % 2^32) #[] Array.push (fun a j => a[j]!)
      k w v i).toList := by
  simp only [WaystoneHash.round, Array.toList_push, Array.getElem!_toList]

private theorem schedule_eq (block : Bytes) :
    WaystoneHash.schedule id Nat.add Nat.sub Nat.mul (· % 2^32)
      (fun x y => (x+y) % 2^32) (· ^^^ ·) (· ||| ·)
      (· >>> ·) (fun x n => (x <<< n) % 2^32)
      (fun b i j => (b.drop i).take (j-i)) decode (fun a x => a ++ [x]) (fun a j => a[j]!)
      (fun n f => (List.range n).map f) loop (unpack block) =
    (WaystoneHash.schedule id Nat.add Nat.sub Nat.mul (· % 2^32)
      (fun x y => (x+y) % 2^32) (· ^^^ ·) (· ||| ·)
      (· >>> ·) (fun x n => (x <<< n) % 2^32)
      (fun b i j => b.extract i j) num Array.push (fun a j => a[j]!)
      (fun n f => (Array.range n).map f) hashNatLoop block).toList := by
  unfold WaystoneHash.schedule
  apply loop_eq
  · simp only [Array.toList_map, Array.toList_range, ← unpack_extract, decode_eq]
  · exact extend_eq

private theorem constants_eq :
    WaystoneHash.constants id (fun x : Nat => x % 2^32) [] (fun a x => a ++ [x]) =
    (WaystoneHash.constants id (fun x : Nat => x % 2^32) #[] Array.push).toList := by
  simp only [WaystoneHash.constants, Array.toList_push]

private theorem compress_eq (state : Array Nat) (block : Bytes) :
    WaystoneHash.compress id Nat.add Nat.sub Nat.mul (· % 2^32)
      (fun x y => (x+y) % 2^32) (· ^^^ ·) (· &&& ·) (· ||| ·)
      (fun x => 2^32 - 1 - x) (· >>> ·) (fun x n => (x <<< n) % 2^32)
      (fun b i j => (b.drop i).take (j-i)) decode [] (fun a x => a ++ [x]) (fun a i => a[i]!)
      (fun n f => (List.range n).map f) List.zipWith loop state.toList (unpack block) =
    (WaystoneHash.compress id Nat.add Nat.sub Nat.mul (· % 2^32)
      (fun x y => (x+y) % 2^32) (· ^^^ ·) (· &&& ·) (· ||| ·)
      (fun x => 2^32 - 1 - x) (· >>> ·) (fun x n => (x <<< n) % 2^32)
      (fun b i j => b.extract i j) num #[] Array.push (fun a i => a[i]!)
      (fun n f => (Array.range n).map f) Array.zipWith hashNatLoop state block).toList := by
  simp only [WaystoneHash.compress, schedule_eq, constants_eq, Array.toList_zipWith]
  rw [loop_eq _ _ _ _ _ _ rfl (round_eq _ _)]

private theorem blocks_eq (padded : Bytes) :
    WaystoneHash.blocks id Nat.add Nat.sub Nat.mul Nat.div (· % 2^32)
      (fun x y => (x+y) % 2^32) (· ^^^ ·) (· &&& ·) (· ||| ·)
      (fun x => 2^32 - 1 - x) (· >>> ·) (fun x n => (x <<< n) % 2^32)
      List.length (fun b i j => (b.drop i).take (j-i)) decode [] (fun a x => a ++ [x])
      (fun a i => a[i]!) (fun n f => (List.range n).map f) List.zipWith loop (unpack padded) =
    (WaystoneHash.blocks id Nat.add Nat.sub Nat.mul Nat.div (· % 2^32)
      (fun x y => (x+y) % 2^32) (· ^^^ ·) (· &&& ·) (· ||| ·)
      (fun x => 2^32 - 1 - x) (· >>> ·) (fun x n => (x <<< n) % 2^32)
      Array.size (fun b i j => b.extract i j) num #[] Array.push (fun a i => a[i]!)
      (fun n f => (Array.range n).map f) Array.zipWith hashNatLoop padded).toList := by
  simp only [WaystoneHash.blocks, unpack_length]
  apply loop_eq
  · simp only [WaystoneHash.initial, Array.toList_push]
  · intro s i
    rw [← unpack_extract]
    exact compress_eq s _

private theorem pad_eq (bs : Bytes) :
    WaystoneHash.pad id Nat.sub Nat.mul Nat.mod List.length List.append List.replicate
      encode (unpack bs) =
    unpack (WaystoneHash.pad id Nat.sub Nat.mul Nat.mod Array.size (· ++ ·)
      (fun n x => Array.replicate n x.toUInt8) be bs) := by
  simp only [WaystoneHash.pad, unpack_length, encode_eq, unpack_append]
  simp only [unpack, Array.toList_replicate, List.map_replicate]
  rfl

private theorem output_eq (a : Array Nat) :
    a.toList.foldl (fun b x => List.append b (encode 4 x)) [] =
    unpack (a.foldl (fun b x => b ++ be 4 x) #[]) := by
  rw [← Array.foldl_toList]
  exact List.foldl_hom unpack (init := #[]) (fun b x => by
    rw [unpack_append, encode_eq]
    rfl)

theorem digest_eq (bs : Bytes) : digest (unpack bs) = unpack (hashNat bs) := by
  simp only [digest, hashNat, WaystoneHash.digest, pad_eq, blocks_eq]
  exact output_eq _

end P521.Waystone.ListHash
