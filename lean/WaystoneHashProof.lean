import SHA256
import WaystoneHash

/-!
The same word arrays, byte strings and range folds interpret the portable
hash and the executable verifier. Rewrite the executable loops as folds
to compare their bodies for every input.
-/
namespace P521.Waystone.Refinement
open Spec

def hashLoop (lo hi : Nat) (step : Array UInt32 → Nat → Array UInt32)
    (init : Array UInt32) : Array UInt32 :=
  (List.range' lo [lo:hi].size).foldl step init

private theorem initial_eq :
    WaystoneHash.initial id Nat.toUInt32 #[] Array.push = SHA256.initial := by
  rfl

private theorem constants_eq :
    WaystoneHash.constants id Nat.toUInt32 #[] Array.push = SHA256.constants := by
  rfl

private theorem compress_eq (state : Array UInt32) (block : Bytes) :
    WaystoneHash.compress id Nat.add Nat.sub Nat.mul Nat.toUInt32
      (· + ·) (· ^^^ ·) (· &&& ·) (· ||| ·) (~~~·)
      (fun w n => w >>> n.toUInt32) (fun w n => w <<< n.toUInt32)
      (fun b i j => b.extract i j) num #[] Array.push (fun a i => a[i]!)
      (fun n f => (Array.range n).map f) Array.zipWith hashLoop state block =
    SHA256.compress state block := by
  simp only [WaystoneHash.compress, constants_eq, SHA256.compress,
    Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure]
  rfl

def hash : Bytes → Bytes :=
  WaystoneHash.digest id Nat.add Nat.sub Nat.mul Nat.div Nat.mod
    Nat.toUInt32 UInt32.toNat (· + ·) (· ^^^ ·) (· &&& ·) (· ||| ·) (~~~·)
    (fun w n => w >>> n.toUInt32) (fun w n => w <<< n.toUInt32)
    Array.size #[] (· ++ ·) (fun n x => Array.replicate n x.toUInt8)
    (fun b i j => b.extract i j) num be #[] Array.push (fun a i => a[i]!)
    (fun n f => (Array.range n).map f) Array.zipWith (fun f b a => a.foldl f b) hashLoop

theorem hash_eq (input : Bytes) : hash input = SHA256.digest input := by
  simp only [hash, WaystoneHash.digest, WaystoneHash.blocks, WaystoneHash.pad,
    initial_eq, compress_eq, id, Array.replicate_one, Array.append_singleton,
    SHA256.digest, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    pure_bind, Id.run_pure]
  rfl

end P521.Waystone.Refinement
