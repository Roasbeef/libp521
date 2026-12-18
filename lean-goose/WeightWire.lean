import WeightModel
import Scan
import RowWire
import PublicBatch

namespace Perennial
open P521
open P521.Spec hiding Equation
open github_com.roasbeef.libp521.internal.curve

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

variable [GooseExts]

def rawPoint (q : point) : Triple :=
  ⟨decodeWords q.x',decodeWords q.y',decodeWords q.z'⟩

def rawEquation (e : Equation) : Batch.RawRow :=
  ⟨rawPoint e.key',rawPoint e.nonce',decodeWords e.response',decodeWords e.challenge'⟩

private theorem point_eq (q : point) (t : Triple) (h : PointEncodes q t) :
    rawPoint q = t := by
  unfold rawPoint
  change Triple.mk (Limbs.valOf _) (Limbs.valOf _) (Limbs.valOf _) = _
  rw [h.1.eq,h.2.1.eq,h.2.2.eq]

theorem rawEquation_eq (e : Equation) (row : BatchRow) (h : RowEncodes e row) :
    rawEquation e = row.raw := by
  unfold rawEquation
  rw [point_eq _ _ h.1,point_eq _ _ h.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  rfl

def rawWeighted (p : Equation × Coefficient) : Batch.WeightedRow :=
  (rawEquation p.1,wideValue p.2.arr)

private theorem order_eq (pairs : List (Equation × Coefficient)) :
    (weightedTerms pairs).map (fun p => (p.2,rawPoint p.1)) =
      Batch.contributions (pairs.map rawWeighted) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    simp only [weightedTerms,Batch.contributions,List.map_cons,List.flatMap_cons,
      List.cons_append,List.nil_append] at ih ⊢
    rw [ih]
    rfl

-- The accepted weights and row counts select the arithmetic branch
-- of CheckBatchNonConst. Preserve the exact terms used by the scan.
theorem weighted_trace (rs : List Equation) (ws : List Coefficient) (ok : Bool)
    (count : rs ≠ [] ∧ rs.length = ws.length)
    (valid : ∀ w ∈ ws, 0 < wideValue w.arr ∧ wideValue w.arr < n)
    (h : BatchResult rs ws ok) :
    ∃ ts : List term, Batch.weightedCheck (fun t => decodeWords t.k') termPoint ts
      ((rs.zip ws).map rawWeighted) ok := by
  rw [BatchResult,ite_eq_right (not_or_intro count.1 (fun bad => bad count.2)),
      ite_eq_left valid] at h
  obtain ⟨ts,_,order,result⟩ := h
  refine ⟨ts,?_,?_⟩
  · have eq := congrArg (List.map fun p => (p.2,rawPoint p.1)) order
    rw [List.map_map,order_eq] at eq
    exact eq
  · dsimp only at result ⊢
    rw [scanTerms_eq] at result
    unfold Batch.totalResponse
    rw [List.foldl_map]
    exact result

-- The first coefficient is one. The reader supplies all later
-- coefficients, with the same masking and rejection rule as Go.
omit [GooseExts] in
theorem valid_draws (draws : List (List w8))
    (good : ∀ y ∈ draws, y.length = 66 ∧ goodDraw y) :
    ∀ w ∈ unitCoefficient :: draws.map drawWeight,
      0 < wideValue w.arr ∧ wideValue w.arr < n := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · have unit : wideValue unitCoefficient.arr = 1 := by decide
    rw [unit]
    decide
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
  obtain ⟨len,nz,small⟩ := good y hy
  have width : (maskSecret y).length = 66 := by simp [maskSecret,len]
  exact ⟨Nat.pos_of_ne_zero (mt (bytes_zero _ width).mp nz),small⟩

theorem prepared_at (xs : List BatchInput) (rs : List Equation)
    (ready : prepared xs rs xs.length) (j : Nat) (hj : j < xs.length) :
    ∃ e, rs[j]? = some e ∧ itemMissing xs[j] = false ∧
      Batch.prepare Spec.shake (transcriptBytes xs[j].packedKey) (transcriptBytes xs[j].msg)
        (transcriptBytes (xs[j].sig.take 66)) (transcriptBytes (xs[j].sig.drop 66)) =
        some (rawEquation e) ∧ (transcriptBytes (xs[j].sig.take 66)).size = 66 := by
  obtain ⟨e,row,index,item,enc⟩ := ready j hj xs[j] (List.getElem?_eq_getElem hj)
  unfold itemRow at item
  split at item
  · contradiction
  rename_i present
  refine ⟨e,index,Bool.eq_false_iff.mpr present,?_,?_⟩
  · rw [← prepareRow_exact,item,rawEquation_eq _ _ enc]
    rfl
  · simp [transcriptBytes,xs[j].sigLen]

-- All successful reads yield a nonempty list of matching length.
-- Every row in the weighted list comes from one of the caller's inputs.
theorem successful_batch (xs : List BatchInput) (rs : List Equation)
    (draws : List (List w8)) (ok : Bool)
    (len : rs.length = xs.length) (ready : prepared xs rs xs.length)
    (good : ∀ y ∈ draws, y.length = 66 ∧ goodDraw y)
    (count : draws.length + 1 = xs.length)
    (result : BatchResult rs (unitCoefficient :: draws.map drawWeight) ok) :
    let rows := (rs.zip (unitCoefficient :: draws.map drawWeight)).map rawWeighted
    (∃ ts : List term, Batch.weightedCheck (fun t => decodeWords t.k') termPoint ts rows ok) ∧
    ∀ r ∈ rows, 0 < r.2 ∧ r.2 < n ∧
      ∃ x ∈ xs, itemMissing x = false ∧
        Batch.prepare Spec.shake (transcriptBytes x.packedKey) (transcriptBytes x.msg)
          (transcriptBytes (x.sig.take 66)) (transcriptBytes (x.sig.drop 66)) = some r.1 ∧
        (transcriptBytes (x.sig.take 66)).size = 66 := by
  have weights := valid_draws draws good
  refine ⟨weighted_trace rs _ ok ⟨?_,?_⟩ weights result,?_⟩
  · intro empty
    rw [empty,List.length_nil] at len
    omega
  · simp [len,count]
  intro r hr
  obtain ⟨⟨e,w⟩,pair,rfl⟩ := List.mem_map.mp hr
  have weight := weights w (List.of_mem_zip pair).2
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (List.of_mem_zip pair).1
  have bound : j < xs.length := len ▸ hj
  obtain ⟨e',index,present,correct,width⟩ := prepared_at xs rs ready j bound
  rw [List.getElem?_eq_getElem hj,eq] at index
  cases index
  exact ⟨weight.1,weight.2,xs[j],List.getElem_mem _,present,correct,width⟩

end Perennial
