import WaystoneHashProof
import WaystoneWords

/-!
Project the machine words to natural numbers after every operation.
Mapping the projection across a range fold handles schedule expansion,
the 64 rounds and the traversal of all padded blocks.
-/
namespace P521.Waystone.Refinement
open Spec

def hashNatLoop (lo hi : Nat) (step : Array Nat → Nat → Array Nat)
    (init : Array Nat) : Array Nat :=
  (List.range' lo [lo:hi].size).foldl step init

def hashNat : Bytes → Bytes :=
  WaystoneHash.digest id Nat.add Nat.sub Nat.mul Nat.div Nat.mod
    (· % 2^32) id (fun x y => (x+y) % 2^32) (· ^^^ ·) (· &&& ·) (· ||| ·)
    (fun x => 2^32 - 1 - x) (· >>> ·) (fun x n => (x <<< n) % 2^32)
    Array.size #[] (· ++ ·) (fun n x => Array.replicate n x.toUInt8)
    (fun b i j => b.extract i j) num be #[] Array.push (fun a i => a[i]!)
    (fun n f => (Array.range n).map f) Array.zipWith (fun f b a => a.foldl f b) hashNatLoop

private theorem get_map (a : Array UInt32) (i : Nat) :
    (a.map UInt32.toNat)[i]! = a[i]!.toNat := by
  by_cases h : i < a.size
  · rw [getElem!_pos _ _ (by simpa using h), getElem!_pos a i h, Array.getElem_map]
  · rw [getElem!_neg _ _ (by simpa using h), getElem!_neg a i h]
    rfl

private theorem loop_map (lo hi : Nat)
    (f : Array Nat → Nat → Array Nat) (g : Array UInt32 → Nat → Array UInt32)
    (a : Array Nat) (b : Array UInt32) (seed : a = b.map UInt32.toNat)
    (step : ∀ s i, f (s.map UInt32.toNat) i = (g s i).map UInt32.toNat) :
    hashNatLoop lo hi f a = (hashLoop lo hi g b).map UInt32.toNat := by
  subst a
  unfold hashNatLoop hashLoop
  induction List.range' lo [lo:hi].size generalizing b with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, step, ih]

private theorem extend_map (w : Array UInt32) (i : Nat) :
    WaystoneHash.extend id Nat.sub (fun x y => (x+y) % 2^32) (· ^^^ ·) (· ||| ·)
      (· >>> ·) (fun x n => (x <<< n) % 2^32)
      Array.push (fun a j => a[j]!) (w.map UInt32.toNat) i =
    (WaystoneHash.extend id Nat.sub (· + ·) (· ^^^ ·) (· ||| ·)
      (fun x n => x >>> n.toUInt32) (fun x n => x <<< n.toUInt32)
      Array.push (fun a j => a[j]!) w i).map UInt32.toNat := by
  simp (disch := decide) only [WaystoneHash.extend, WaystoneHash.rot, id, get_map,
    Array.map_push, Words.add, Words.xor, Words.bor, Words.shr, Words.shl]

private theorem round_map (k w v : Array UInt32) (i : Nat) :
    WaystoneHash.round id Nat.sub (fun x y => (x+y) % 2^32)
      (· ^^^ ·) (· &&& ·) (· ||| ·) (fun x => 2^32 - 1 - x)
      (· >>> ·) (fun x n => (x <<< n) % 2^32) #[] Array.push (fun a j => a[j]!)
      (k.map UInt32.toNat) (w.map UInt32.toNat) (v.map UInt32.toNat) i =
    (WaystoneHash.round id Nat.sub (· + ·) (· ^^^ ·) (· &&& ·) (· ||| ·) (~~~·)
      (fun x n => x >>> n.toUInt32) (fun x n => x <<< n.toUInt32)
      #[] Array.push (fun a j => a[j]!) k w v i).map UInt32.toNat := by
  simp (disch := decide) only [WaystoneHash.round, WaystoneHash.rot, id, get_map,
    Array.map_push, Array.map_empty, Words.add, Words.xor, Words.band, Words.bor,
    Words.inv, Words.shr, Words.shl]

private theorem schedule_map (block : Bytes) :
    WaystoneHash.schedule id Nat.add Nat.sub Nat.mul (· % 2^32)
      (fun x y => (x+y) % 2^32) (· ^^^ ·) (· ||| ·)
      (· >>> ·) (fun x n => (x <<< n) % 2^32)
      (fun b i j => b.extract i j) num Array.push (fun a j => a[j]!)
      (fun n f => (Array.range n).map f) hashNatLoop block =
    (WaystoneHash.schedule id Nat.add Nat.sub Nat.mul Nat.toUInt32
      (· + ·) (· ^^^ ·) (· ||| ·)
      (fun x n => x >>> n.toUInt32) (fun x n => x <<< n.toUInt32)
      (fun b i j => b.extract i j) num Array.push (fun a j => a[j]!)
      (fun n f => (Array.range n).map f) hashLoop block).map UInt32.toNat := by
  unfold WaystoneHash.schedule
  apply loop_map
  · rw [Array.map_map]
    rfl
  · exact extend_map

private theorem constants_map :
    WaystoneHash.constants id (fun x : Nat => x % 2^32) #[] Array.push =
    (WaystoneHash.constants id Nat.toUInt32 #[] Array.push).map UInt32.toNat := by
  simp only [WaystoneHash.constants, Array.map_push, Array.map_empty, Words.word]

private theorem compress_map (state : Array UInt32) (block : Bytes) :
    WaystoneHash.compress id Nat.add Nat.sub Nat.mul (· % 2^32)
      (fun x y => (x+y) % 2^32) (· ^^^ ·) (· &&& ·) (· ||| ·)
      (fun x => 2^32 - 1 - x) (· >>> ·) (fun x n => (x <<< n) % 2^32)
      (fun b i j => b.extract i j) num #[] Array.push (fun a i => a[i]!)
      (fun n f => (Array.range n).map f) Array.zipWith hashNatLoop (state.map UInt32.toNat) block =
    (WaystoneHash.compress id Nat.add Nat.sub Nat.mul Nat.toUInt32
      (· + ·) (· ^^^ ·) (· &&& ·) (· ||| ·) (~~~·)
      (fun w n => w >>> n.toUInt32) (fun w n => w <<< n.toUInt32)
      (fun b i j => b.extract i j) num #[] Array.push (fun a i => a[i]!)
      (fun n f => (Array.range n).map f) Array.zipWith hashLoop state block).map UInt32.toNat := by
  simp only [WaystoneHash.compress, schedule_map, constants_map]
  rw [loop_map _ _ _ _ _ _ rfl (round_map _ _), Array.zipWith_map, Array.map_zipWith]
  simp only [Words.add]

private theorem blocks_map (padded : Bytes) :
    WaystoneHash.blocks id Nat.add Nat.sub Nat.mul Nat.div (· % 2^32)
      (fun x y => (x+y) % 2^32) (· ^^^ ·) (· &&& ·) (· ||| ·)
      (fun x => 2^32 - 1 - x) (· >>> ·) (fun x n => (x <<< n) % 2^32)
      Array.size (fun b i j => b.extract i j) num #[] Array.push (fun a i => a[i]!)
      (fun n f => (Array.range n).map f) Array.zipWith hashNatLoop padded =
    (WaystoneHash.blocks id Nat.add Nat.sub Nat.mul Nat.div Nat.toUInt32
      (· + ·) (· ^^^ ·) (· &&& ·) (· ||| ·) (~~~·)
      (fun w n => w >>> n.toUInt32) (fun w n => w <<< n.toUInt32)
      Array.size (fun b i j => b.extract i j) num #[] Array.push (fun a i => a[i]!)
      (fun n f => (Array.range n).map f) Array.zipWith hashLoop padded).map UInt32.toNat := by
  unfold WaystoneHash.blocks
  apply loop_map
  · simp only [WaystoneHash.initial, Array.map_push, Array.map_empty, Words.word]
  · intro s i
    exact compress_map s _

theorem hashNat_eq (input : Bytes) : hashNat input = hash input := by
  simp only [hashNat, hash, WaystoneHash.digest, blocks_map, Array.foldl_map]
  rfl

end P521.Waystone.Refinement
