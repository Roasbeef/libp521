import WeightWire
import BatchDraws

namespace Perennial
open P521 P521.Spec
open github_com.roasbeef.libp521.internal.curve

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

private theorem append_last (xs : List w8) (v : w8) :
    wideValue (xs ++ [v]) = wideValue xs * 256 + v.toNat := by
  unfold wideValue num
  rw [← Array.foldl_toList,← Array.foldl_toList]
  simp only [List.map_append,List.map_cons,List.map_nil,List.foldl_append,
    List.foldl_cons,List.foldl_nil,UInt8.toNat_ofBitVec]

-- Only bit zero of the first byte survives. Appending each remaining
-- byte increases the modulus by a factor of 256.
private theorem first_bit (x : w8) (xs : List w8) :
    wideValue ((x &&& W8 1) :: xs) = wideValue (x :: xs) % (2 * 256^xs.length) := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil =>
    rw [List.reverse_nil]
    simp only [wideValue,num,← Array.foldl_toList,List.map_cons,List.map_nil,
      List.foldl_cons,List.foldl_nil,UInt8.toNat_ofBitVec,List.length_nil,Nat.pow_zero,
      Nat.zero_mul,Nat.zero_add,Nat.mul_one]
    rw [BitVec.toNat_and]
    exact Nat.and_one_is_mod _
  | cons v ys ih =>
    rw [List.reverse_cons]
    rw [← List.cons_append,← List.cons_append,append_last,append_last,ih,
      List.length_append,List.length_singleton,Nat.pow_succ,← Nat.mul_assoc]
    have small : v.toNat < 256 := v.isLt
    rw [Nat.mul_comm (2 * 256^ys.reverse.length) 256,Nat.mod_mul (a := 256)]
    have div (z : Nat) : (z*256 + v.toNat)/256 = z := by omega
    rw [div]
    omega

theorem mask_exact (xs : List w8) (size : xs.length = 66) :
    wideValue (maskSecret xs) = wideValue xs % 2^521 := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have width : xs.length = 65 := by simp at size; exact size
    change wideValue ((x &&& W8 1) :: xs) = _
    rw [first_bit,width]

-- Compare both acceptance and rejection of a complete reader draw.
theorem sample_exact (ys : List w8) (size : ys.length = 66) :
    coefficient (transcriptBytes ys) =
      if goodDraw ys then some (wideValue (maskSecret ys)) else none := by
  have width : (transcriptBytes ys).size = 66 := by simp [transcriptBytes,size]
  have len : (maskSecret ys).length = 66 := by simp [maskSecret,size]
  have guardEq : goodDraw ys ↔ 0 < wideValue (maskSecret ys) ∧ wideValue (maskSecret ys) < n := by
    unfold goodDraw
    rw [Nat.pos_iff_ne_zero,ne_eq,ne_eq,bytes_zero _ len]
    rfl
  have mask : num (transcriptBytes ys) % 2^521 = wideValue (maskSecret ys) :=
    (mask_exact ys size).symm
  simp only [coefficient,width,guard,ite_true,pure_bind,mask]
  by_cases h : goodDraw ys
  · rw [ite_eq_left h,ite_eq_left (guardEq.mp h)]
    rfl
  rw [ite_eq_right h,ite_eq_right (mt guardEq.mpr h)]
  rfl

theorem samples_exact (draws : List (List w8))
    (good : ∀ y ∈ draws, y.length = 66 ∧ goodDraw y) :
    (draws.map transcriptBytes).mapM coefficient =
      some (draws.map fun y => wideValue (maskSecret y)) := by
  induction draws with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨width,h⟩ := good y (by simp)
    rw [List.map_cons,List.mapM_cons,sample_exact y width,ite_eq_left h,
      ih (fun t ht => good t (by simp [ht]))]
    rfl

variable [GooseExts]

def wireItem (x : BatchInput) : Batch.WireItem :=
  (transcriptBytes x.packedKey,transcriptBytes x.msg,transcriptBytes x.sig)

-- Preserve indices across the zip, including repeated signatures.
theorem ordered_batch (xs : List BatchInput)
    (rs : List github_com.roasbeef.libp521.internal.curve.Equation)
    (draws : List (List w8)) (ok : Bool)
    (len : rs.length = xs.length) (ready : prepared xs rs xs.length)
    (good : ∀ y ∈ draws, y.length = 66 ∧ goodDraw y)
    (count : draws.length + 1 = xs.length)
    (result : BatchResult rs (unitCoefficient :: draws.map drawWeight) ok) :
    let rows := (rs.zip (unitCoefficient :: draws.map drawWeight)).map rawWeighted
    (∃ ts : List term, Batch.weightedCheck (fun t => decodeWords t.k') termPoint ts rows ok) ∧
    Batch.orderedDraws (xs.map wireItem) (draws.map transcriptBytes) rows
      (draws.map fun y => wideValue (maskSecret y)) := by
  intro rows
  obtain ⟨check,valid⟩ := successful_batch xs rs draws ok len ready good count result
  let ws := unitCoefficient :: draws.map drawWeight
  have same : ws.length = rs.length := by simp [ws,len,count]
  have size : rows.length = xs.length := by simp [rows,len,count]
  refine ⟨check,by rw [List.length_map,size],?_,by rw [List.length_map,size,count],
    samples_exact draws good,?_,fun r h => (valid r h).2.1⟩
  · intro i hi hj
    have bound : i < xs.length := size ▸ hj
    obtain ⟨e,index,_,row,width⟩ := prepared_at xs rs ready i bound
    have ri : i < rs.length := len.symm ▸ bound
    rw [List.getElem?_eq_getElem ri] at index
    cases index
    dsimp only
    rw [List.getElem_map]
    refine ⟨transcriptBytes (xs[i].sig.take 66),
      transcriptBytes (xs[i].sig.drop 66),?_,?_,width,?_,?_⟩
    · change transcriptBytes xs[i].sig = _ ++ _
      apply Array.toList_inj.mp
      simp only [transcriptBytes,Array.toList_append,List.toList_toArray,
        ← List.map_append,List.take_append_drop]
    · simp [wireItem,transcriptBytes,xs[i].packedKeyLen]
    · simp [transcriptBytes,xs[i].sigLen]
    · simpa only [rows,List.getElem_map,List.getElem_zip,rawWeighted,wireItem] using row
  · have eq := congrArg (List.map fun w : Coefficient => wideValue w.arr)
      (List.map_snd_zip (l₁ := rs) (l₂ := ws) (Nat.le_of_eq same))
    rw [List.map_map] at eq
    unfold rows
    rw [List.map_map]
    have one : wideValue unitCoefficient.arr = 1 := by decide
    simp only [ws,List.map_cons,List.map_map,one] at eq
    exact eq.symm

end Perennial
