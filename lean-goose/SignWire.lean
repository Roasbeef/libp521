import SignTrace
import SignPublic

namespace Perennial
open P521 P521.Spec

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

-- Splitting the candidate signature uses the first 66 bytes even
-- when its nonce coordinate begins with one or more zero bytes.
private theorem split_candidate (sig : List w8) (r s : Bytes)
    (size : r.size = 66) (wire : transcriptBytes sig = r ++ s) :
    transcriptBytes (sig.take 66) = r ∧ transcriptBytes (sig.drop 66) = s := by
  have parts := congrArg Array.toList wire
  simp only [transcriptBytes,Array.toList_append,List.toList_toArray] at parts
  have len : r.toList.length = 66 := by simp [size]
  constructor
  · apply Array.toList_inj.mp
    simp only [transcriptBytes,List.toList_toArray,List.map_take,parts,← len,List.take_left]
  · apply Array.toList_inj.mp
    simp only [transcriptBytes,List.toList_toArray,List.map_drop,parts,← len,List.drop_left]

-- Both the public and internal signing postconditions carry signResult.
-- Forget the Go representation only after splitting and checking the
-- exact candidate that the implementation handed to Verify.
theorem signResult_trace (sp : Spec.Profile) (secret m aux : List w8)
    (out : GoArray w8 132) (ok : Bool) (h : signResult sp secret m aux out ok) :
    Triple.signTrace sp (wideValue secret) (transcriptBytes m) (transcriptBytes aux)
      (if ok then some (transcriptBytes out.arr) else none) := by
  unfold signResult at h
  unfold Triple.signTrace
  dsimp only at h ⊢
  split at h
  case isFalse bad =>
    rw [ite_eq_right bad,h.1]
    rfl
  rename_i good
  rw [ite_eq_left good]
  obtain ⟨d,pk,hd,h⟩ := h
  refine ⟨decodeWords d,transcriptBytes pk.arr,hd.2,?_⟩
  unfold Triple.signNonce
  dsimp only
  split at h
  case isTrue zero =>
    rw [ite_eq_left zero,h.1]
    rfl
  rename_i nonzero
  rw [ite_eq_right nonzero]
  obtain ⟨a,r,hr,sig,wire,check⟩ := h
  refine ⟨decodeWords a,transcriptBytes r.arr,hr.2,?_⟩
  have len : (transcriptBytes r.arr).size = 66 := by
    have width := congrArg Array.size hr.2.2
    simpa only [transcriptBytes,be,Array.size_map,Array.size_range] using width
  obtain ⟨left,right⟩ := split_candidate _ _ _ len wire
  have test := verifyTriple_iff sp pk.arr m sig.arr
  rw [left,right] at test
  split at check
  · rename_i yes
    refine Or.inl ⟨test.mp yes,?_⟩
    rw [check.1,check.2,wire]
    rfl
  · rename_i no
    refine Or.inr ⟨mt test.mpr no,?_⟩
    rw [check.1]
    rfl

end Perennial
