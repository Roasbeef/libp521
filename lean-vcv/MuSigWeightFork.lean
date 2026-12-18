import MuSigRosterEquation

/-!
The program sees uniform scalar weights for one ordered roster. A successful
run returns the discrete log of the aggregate together with its public
additive tweak. Each branch may choose a different tweak. The second key
has weight one, so its random coordinate is unused by the sum.
-/

namespace P521.Spec.Security.MuSig.WeightFork

open SchnorrCurve OracleComp Live.RawChallenge.Reservations
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

abbrev Weights (k : Nat) := Fin k → Scalar
abbrev Adversary (k : Nat) := Weights k → ProbComp (Scalar × Scalar)

local instance (k : Nat) : SampleableType (Weights k) := SampleableType.ofFintype _
local instance : SampleableType Scalarˣ := SampleableType.ofFintype _

def draw (k : Nat) : ProbComp (Weights k) := $ᵗ (Weights k)

variable {k : Nat}

def sum (points : Fin k → Point) (w : Weights k) : Point :=
  ∑ i : Fin k, (if i.val = 1 then (1 : Scalar) else w i) • points i

def wins (points : Fin k → Point) (w : Weights k) (z : Scalar × Scalar) : Prop :=
  (z.1 - z.2) • generator = sum points w

/-- Express the draft's list computation as a sum over positions. -/
theorem weightedKeys_eq_sum (sp : Profile) (keys : List Bytes) :
    weightedKeys sp keys = sum (fun i : Fin keys.length => lift (decodePoint keys[i]))
      (fun i => ↑(hash sp "musig/weight" [Triple.keyDigest sp keys,keys[i]])) := by
  rw [weightedKeys, sum, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [Triple.coefficients]
  intro i hi hi'
  simp [Triple.coefficients, List.getElem_zipIdx]

/-- Translate the signer's coefficient. For the second signer, scale
    every random coefficient while keeping the fixed coefficient one. -/
private def reweight (j : Fin k) (a : Scalarˣ) (w : Weights k) : Weights k :=
  fun i => if j.val = 1 then a.val * w i else if i = j then a.val + w i else w i

private theorem permutes (j : Fin k) (a : Scalarˣ) :
    Function.Bijective (reweight j a) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y h
  funext i
  have eq := congrFun h i
  by_cases second : j.val = 1
  · exact mul_left_cancel₀ a.ne_zero (by simpa [reweight,second] using eq)
  by_cases same : i = j <;> simpa [reweight,second,same] using eq

private def scale (j : Fin k) (a : Scalarˣ) : Scalar :=
  if j.val = 1 then a.val else 1

private def diff (j : Fin k) (a b : Scalarˣ) : Scalar :=
  if j.val = 1 then b.val - a.val else a.val - b.val

private theorem cancel (points : Fin k → Point) (j : Fin k) (w : Weights k) (a b : Scalarˣ) :
    scale j b • sum points (reweight j a w) - scale j a • sum points (reweight j b w) =
      diff j a b • points j := by
  rw [sum, sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single j]
  · by_cases second : j.val = 1 <;>
      simp [scale, reweight, diff, second, ← sub_smul]
  · intro i _ ne
    by_cases second : j.val = 1
    · have other : i.val ≠ 1 := fun h => ne (Fin.ext (h.trans second.symm))
      simp only [scale, reweight, second, ite_true, other, ite_false, ← mul_smul,
        ← mul_assoc, mul_comm b.val a.val, sub_self]
    simp [scale, reweight, second, ne]
  · simp

private structure Trial (k : Nat) where
  a : Scalarˣ
  w : Weights k
  z : Scalar × Scalar

private def trial (j : Fin k) (adv : Adversary k) (w : Weights k) : ProbComp (Trial k) := do
  let a ← $ᵗ Scalarˣ
  let v := reweight j a w
  (fun z => ⟨a,v,z⟩) <$> adv v

private def good (points : Fin k → Point) (x : Trial k) : Prop :=
  wins points x.w x.z

private theorem marginal (points : Fin k → Point) (j : Fin k) (adv : Adversary k) :
    Pr{let x ← draw k >>= trial j adv}[good points x] =
      Pr{let w ← draw k; let z ← adv w}[wins points w z] := by
  let run (a : Scalarˣ) (w : Weights k) : ProbComp (Trial k) :=
    (fun z => ⟨a,w,z⟩) <$> adv w
  have swap := OracleComp.EvalDistEq.bind_bind_swap (draw k) ($ᵗ Scalarˣ)
    (fun w a => run a (reweight j a w))
  refine (swap.prEvent_eq (good points)).trans ?_
  refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun a => ?_
  have uniform := SampleableType.map_uniformSample_evalDistEq_of_bijective (permutes j a)
  simpa only [run, draw, good, monad_norm, Function.comp_def] using
    (uniform.bind_left (run a)).prEvent_eq (good points)

private def extract (j : Fin k) (x y : Trial k) : Scalar :=
  (diff j x.a y.a)⁻¹ *
    (scale j y.a * (x.z.1 - x.z.2) - scale j x.a * (y.z.1 - y.z.2))

private theorem recover (points : Fin k → Point) (j : Fin k) (adv : Adversary k)
    (w : Weights k) (x y : Trial k)
    (hx : x ∈ support (trial j adv w)) (hy : y ∈ support (trial j adv w))
    (okx : good points x) (oky : good points y) (ne : y.a ≠ x.a) :
    extract j x y • generator = points j := by
  have tied (t : Trial k) (ht : t ∈ support (trial j adv w)) :
      t.w = reweight j t.a w := by
    obtain ⟨a,_,h⟩ := mem_support_bind_peel _ _ ht
    dsimp only at h
    rw [support_map] at h
    obtain ⟨z,_,rfl⟩ := h
    rfl
  have nz : diff j x.a y.a ≠ 0 := by
    unfold diff
    split
    · exact sub_ne_zero.mpr fun eq => ne (Units.ext eq)
    · exact sub_ne_zero.mpr fun eq => ne (Units.ext eq.symm)
  unfold good wins at okx oky
  rw [extract, mul_smul, sub_smul, mul_smul, mul_smul, okx, oky,
    tied x hx, tied y hy, cancel, inv_smul_smul₀ nz]

private def pair (j : Fin k) (adv : Adversary k) : ProbComp (Trial k × Trial k) := do
  let w ← draw k
  let x ← trial j adv w
  let y ← trial j adv w
  return (x,y)

private theorem collision (j : Fin k) (adv : Adversary k) :
    Pr{let r ← pair j adv}[r.2.a = r.1.a] ≤ (↑(n-1) : ℝ≥0∞)⁻¹ := by
  unfold pair
  refine prEvent_bind_le_of_forall_le _ _ _ fun w => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun x => ?_
  have hide := EvalDistEq.bind_right ($ᵗ Scalarˣ) fun a =>
    OracleComp.EvalDistEq.map_const (adv (reweight j a w)) a
  have h := SampleableType.prEvent_uniformSample_eq_singleton x.a
  rw [(Nat.prime_iff_card_units n).mp prime_n] at h
  refine le_trans ?_ h.le
  simpa only [trial, monad_norm, Function.comp_def] using (hide.prEvent_eq (· = x.a)).le

/-- Both branches use the same base vector. Each receives a fresh
    perturbation, and the program sees only the resulting weights. -/
def solve (j : Fin k) (adv : Adversary k) : ProbComp Scalar :=
  (fun r => extract j r.1 r.2) <$> pair j adv

/-- The two accepting branches isolate the signer's key unless their
    random units agree. No other signer's discrete log is an input. -/
theorem bound (points : Fin k → Point) (j : Fin k) (adv : Adversary k) :
    Pr{let w ← draw k; let z ← adv w}[wins points w z] ^ 2 ≤
      Pr{let x ← solve j adv}[x • generator = points j] + (↑(n-1) : ℝ≥0∞)⁻¹ := by
  rw [← marginal points j adv]
  have both : Pr{let x ← draw k >>= trial j adv}[good points x] ^ 2 ≤
      Pr{let r ← pair j adv}[good points r.1 ∧ good points r.2] := by
    simpa only [pair, monad_norm, Function.comp_def] using
      prEvent_bind_sq_le_bind_pair (draw k) (trial j adv) (good points)
  rw [add_comm]
  refine both.trans ((prEvent_le_prEvent_add_of_prEvent_and_not_le _ _
    (fun r => r.2.a = r.1.a) _ _ ?_).trans (add_le_add (collision j adv) le_rfl))
  rw [solve, prEvent_map]
  refine prEvent_mono_of_support _ _ _ ?_
  rintro r mem ⟨⟨hx,hy⟩,ne⟩
  obtain ⟨w,_,hw⟩ := mem_support_bind_peel _ _ mem
  obtain ⟨x,mx,h⟩ := mem_support_bind_peel _ _ hw
  obtain ⟨y,my,done⟩ := mem_support_bind_peel _ _ h
  obtain rfl := eq_of_mem_support_pure _ done
  exact recover points j adv w x y mx my hx hy ne

end
end P521.Spec.Security.MuSig.WeightFork
