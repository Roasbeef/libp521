import CompactSignature
import Expand

namespace Perennial
open P521
set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000

private theorem headerBounds (r s : w8) (x z : List w8)
    (hx : x.length = 65) (hz : z.length = 65)
    (hp : wideValue (r::x) % 2^527 < p) (hs : wideValue (s::z) < Spec.n) :
    r.toNat % 128 < 2 ∧ s.toNat < 2 := by
  simp only [wideValue,List.map_cons,Spec.num_cons,List.length_map,hx,hz,
    UInt8.toNat_ofBitVec] at hp hs
  have small := Spec.num_tail_bound (x.map UInt8.ofBitVec)
  rw [List.length_map,hx] at small
  have := r.isLt
  unfold p B at hp
  unfold Spec.n at hs
  omega

-- A valid nonce and response leave all reserved bits clear. The Go
-- header writes exactly the three bits in the executable Lean codec.
theorem compactBytes_spec {xs : List w8} (len : xs.length = 132)
    (hp : wideValue (xs.take 66) % 2^527 < p) (hs : wideValue (xs.drop 66) < Spec.n) :
    Spec.Compact.encode (transcriptBytes xs) = some (transcriptBytes (compactBytes xs)) ∧
    expandBytes (compactBytes xs) = xs := by
  obtain ⟨r,x,z,hx,hz,rfl⟩ := split66 xs 66 len
  obtain _ | ⟨s,z⟩ := z
  · contradiction
  have width : (r::x).length = 66 := by simp [hx]
  rw [← width,List.take_left] at hp
  rw [← width,List.drop_left] at hs
  have sz : z.length = 65 := by simpa using hz
  obtain ⟨a,b⟩ := headerBounds r s x z hx sz hp hs
  rw [compactBytes_parts r s x z hx,expandBytes_parts _ x z hx]
  have bits : ((r ||| (s <<< W64 1)) &&& W8 253) = r ∧
      ((r ||| (s <<< W64 1)) >>> W64 1 &&& W8 1) = s ∧
      UInt8.ofBitVec (r ||| (s <<< W64 1)) =
        Spec.Compact.join (UInt8.ofBitVec r) (UInt8.ofBitVec s) := by
    have := r.isLt
    have casesR : r = W8 0 ∨ r = W8 1 ∨ r = W8 128 ∨ r = W8 129 := by
      simp [← BitVec.toNat_inj,W8] <;> omega
    have casesS : s = W8 0 ∨ s = W8 1 := by
      simp [← BitVec.toNat_inj,W8] <;> omega
    rcases casesR with rfl | rfl | rfl | rfl <;> rcases casesS with rfl | rfl <;> decide
  refine ⟨?_,by rw [bits.1,bits.2.1]⟩
  simp only [transcriptBytes,List.cons_append,List.map_cons,List.map_append,bits.2.2]
  exact Spec.Compact.encode_parts _ _ _ _ (by simp [hx]) (by simp [sz]) a b

-- The unpacker preserves bits 2 through 6. If ValidSignature accepts
-- the restored point, those five reserved bits must have been zero.
theorem expandBytes_spec {xs : List w8} (len : xs.length = 131)
    (hp : wideValue ((expandBytes xs).take 66) % 2^527 < p)
    (hs : wideValue ((expandBytes xs).drop 66) < Spec.n) :
    Spec.Compact.decode (transcriptBytes xs) = some (transcriptBytes (expandBytes xs)) := by
  obtain ⟨h,x,z,hx,hz,rfl⟩ := split66 xs 65 len
  rw [expandBytes_parts _ _ _ hx] at hp hs ⊢
  have width : ((h &&& W8 253)::x).length = 66 := by simp [hx]
  rw [← width,List.take_left] at hp
  rw [← width,List.drop_left] at hs
  have a := (headerBounds _ _ _ _ hx hz hp hs).1
  have bits : h.toNat%128 < 4 ∧
      UInt8.ofBitVec (h &&& W8 253) = Spec.Compact.pointHead (UInt8.ofBitVec h) ∧
      UInt8.ofBitVec ((h >>> W64 1) &&& W8 1) = Spec.Compact.scalarHead (UInt8.ofBitVec h) := by
    clear len hp hs width
    revert h; decide
  simp only [transcriptBytes,List.cons_append,List.map_cons,List.map_append,bits.2.1,bits.2.2]
  exact Spec.Compact.decode_parts _ _ _ (by simp [hx]) (by simp [hz]) bits.1

-- Every byte of an accepted wire signature survives a round trip.
-- In particular the decoder cannot silently normalize a second header.
theorem compact_expand {xs : List w8} (len : xs.length = 131)
    (hp : wideValue ((expandBytes xs).take 66) % 2^527 < p)
    (hs : wideValue ((expandBytes xs).drop 66) < Spec.n) :
    compactBytes (expandBytes xs) = xs := by
  have a := (compactBytes_spec (expandBytes_len len) hp hs).1
  have b := (Spec.Compact.encode_decode (expandBytes_spec len hp hs)).1
  have same := congrArg (fun bytes => bytes.toList.map UInt8.toBitVec)
    (Option.some.inj (a.symm.trans b))
  simpa [transcriptBytes,Function.comp_def] using same

end Perennial
