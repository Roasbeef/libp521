import FinishModel
import RoundWire
import PendingSign

namespace Perennial
open P521 P521.Spec
open github_com.roasbeef.libp521.internal.curve

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

def partsOf (k : GoArray w8 67) : Triple.Encoded :=
  ⟨UInt8.ofBitVec (k.arr.headD 0),transcriptBytes k.arr.tail⟩

theorem compressed_parts (d : Nat) (k : GoArray w8 67)
    (h : Compressed (Triple.accumulate d 105) k true) : (partsOf k).fromScalar d := by
  have sec := compressed_sec _ _ h
  have width := congrArg Array.size sec.2
  simp only [transcriptBytes,List.size_toArray,List.length_map,Array.size_append,be,
    Array.size_map,Array.size_range] at width
  obtain ⟨xs⟩ := k
  cases xs with
  | nil => simp at width
  | cons x xs =>
    have eq : #[UInt8.ofBitVec x] ++ transcriptBytes xs = transcriptBytes (x::xs) := by
      apply Array.toList_inj.mp
      simp [transcriptBytes]
    unfold Triple.Encoded.fromScalar partsOf
    simp only [List.headD_cons,List.tail_cons,eq]
    exact sec

theorem local_check_iff (pk u v : GoArray w8 67) (z b e w : Nat) (odd : w64) :
    partialEquation (readPoint pk) (readPoint u) (readPoint v) z b e w odd = true ↔
      Triple.localCheck (partsOf pk) (partsOf u) (partsOf v) z b e w odd.toNat := by
  rw [partial_equation_iff]
  simp only [readPoint,decoded_iff,Triple.localCheck,Triple.Encoded.reads,partsOf]

variable [GooseExts] [DecidableEq PublicNonce]

theorem finish_trace (sp : Spec.Profile) (g : SigningGroup) (i : w64) (early : Bool)
    (m supplied : List w8) (key : GoArray w8 67) (own : PublicNonce)
    (ns : List PublicNonce) (w : scalar) (d k1 k2 : Nat) (finish : GoFunc)
    (out : GoArray w8 66) (ok : Bool)
    (parent : Compressed (Triple.accumulate d 105) key true)
    (pair : NonceOutput k1 k2 own finish true)
    (total : w64) (ready : NonceRoster i total total own ns ∧ ns.length = sint.nat g.keys'.len)
    (message : early = true ∨ supplied = m)
    (result : FinishResult sp g i early m supplied key own ns w d k1 k2 out ok) :
    ∃ t valid, RoundResult sp g supplied (sumNonces ns) t valid ∧
      if valid then
        decodeWords t.b' < n ∧ t.odd'.toNat ≤ 1 ∧
        Triple.finishTrace d k1 k2 (decodeWords t.b') (decodeWords t.e') (decodeWords w)
          t.odd'.toNat (if ok then some (transcriptBytes out.arr) else none)
      else ok = false ∧ out = zero_val (GoArray w8 66) := by
  rw [FinishResult,ite_eq_left (And.intro ready.2 (And.intro ready.1.localPair message))] at result
  obtain ⟨t,valid,round,h⟩ := result
  refine ⟨t,valid,round,?_⟩
  cases valid
  · simpa only [Bool.false_eq_true, _root_.false_and,ite_false] using h
  simp only [ite_true]
  obtain ⟨b,_,bit,_⟩ := round_canonical round
  unfold NonceOutput at pair
  dsimp only at pair h
  split at pair
  · cases pair.1
  refine ⟨b.2,by rcases bit with h | h <;> rw [h] <;> decide,
    _,_,_,compressed_parts _ _ parent,compressed_parts _ _ pair.2.1,
    compressed_parts _ _ pair.2.2.1,?_⟩
  split at h
  · rename_i accepted
    left
    rw [h.1,h.2]
    exact ⟨(local_check_iff _ _ _ _ _ _ _ _).mp accepted.2,rfl⟩
  · rename_i rejected
    right
    rw [h.1]
    exact ⟨fun h => rejected ⟨rfl,(local_check_iff _ _ _ _ _ _ _ _).mpr h⟩,rfl⟩

end Perennial
