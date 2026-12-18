import MuSigOMDL
import P521WideChallenge
import VCVio.EvalDist.ProbabilityBounds

/-!
A second signing request for one pair may come from a sibling replay.
Fix the first equation before drawing the second binding. The second
weighted challenge can depend on both the first share and the new binding.
A prior binding read need not have the fresh law. No address selection or
third distinct signing request is covered by the fresh-draw bound.
-/
namespace P521.Spec.Security.MuSig.OMDL.Replay

open SchnorrCurve OracleComp OracleSpec
open scoped ENNReal
noncomputable section

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

local instance : SampleableType Scalar := SampleableType.ofFintype _

/-- With a fixed binding, a repeated weighted challenge gets the cached
    share. A different one would require a new equation with the same
    nonce coefficients. -/
theorem fixed (a : Coeff) (z ea : Scalar) :
    (Slot.once a z).plan ⟨a.b,ea⟩ = .reply (if ea = a.ea then some z else none) := by
  cases a
  simp [Slot.plan]

theorem independent (a r : Coeff) (z : Scalar) (ne : r.b ≠ a.b) :
    (Slot.once a z).plan r = .read (fun w => .twice a z r w ne) := by
  simp [Slot.plan,ne]

/-- After two reads only the two exact repeats remain available. -/
theorem third (a r c : Coeff) (z w : Scalar) (ne : r.b ≠ a.b) :
    (Slot.twice a z r w ne).plan c =
      .reply (if c = a then some z else if c = r then some w else none) := rfl

theorem rejected_iff (a r : Coeff) (z : Scalar) :
    (Slot.once a z).plan r = .reply none ↔ r.ea ≠ a.ea ∧ r.b = a.b := by
  rcases r with ⟨b,ea⟩
  by_cases h : b = a.b
  · subst b
    rw [fixed]
    simp
  simp [Slot.plan,h]

/-- The random choice of the second weighted challenge can depend on
    the binding. Only its law at the original binding contributes. -/
theorem rejection_eq (a : Coeff) (z : Scalar) (draw : ProbComp Scalar)
    (choose : Scalar → ProbComp Scalar) :
    Pr{let b ← draw; let ea ← choose b}[(Slot.once a z).plan ⟨b,ea⟩ = .reply none] =
      Pr{let ea ← choose a.b}[ea ≠ a.ea] * Pr{let b ← draw}[b = a.b] := by
  refine Eq.trans ?_ (prEvent_bind_and_eq_mul draw (fun _ => choose a.b)
    (· ≠ a.ea) (· = a.b) fun _ => rfl)
  refine prEvent_bind_congr_of_forall _ _ _ _ _ fun b => ?_
  by_cases h : b = a.b
  · subst b
    simp only [rejected_iff]
  simp [rejected_iff,h]

theorem uniform_rejection (a : Coeff) (z : Scalar) (choose : Scalar → ProbComp Scalar) :
    Pr{let b ← $ᵗ Scalar; let ea ← choose b}[(Slot.once a z).plan ⟨b,ea⟩ = .reply none] ≤
      (n : ℝ≥0∞)⁻¹ := by
  rw [rejection_eq,SampleableType.prEvent_uniformSample_eq_singleton,ZMod.card]
  exact mul_le_of_le_one_left' (prEvent_le_one _)

/-- Each residue has at most two preimages among the low 521 bits.
    The quotient distinguishes any two members of the same fiber. -/
theorem reduced_hit (b : Scalar) :
    Pr{let u ← $ᵗ ChallengeDraw}[reducedChallenge u = b] ≤
      2 / (2^521 : Nat) := by
  rw [← prEvent_map ($ᵗ ChallengeDraw : ProbComp _) reducedChallenge (· = b),
    reducedChallenge_law.prEvent_eq,prEvent_map,SampleableType.prEvent_uniformSample,
    Fintype.card_fin]
  apply ENNReal.div_le_div_right
  suffices (Finset.univ.filter fun u : Fin (2^521) => (u.val : Scalar) = b).card ≤
      (Finset.range 2).card by
    rw [Finset.card_range] at this
    exact_mod_cast this
  refine Finset.card_le_card_of_injOn (fun u => u.val / n) ?_ ?_
  · intro u _
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul prime_n.pos).mpr
      (u.isLt.trans_le (by decide)))
  · intro u hu v hv h
    have same := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    have remainder := congrArg ZMod.val same
    rw [ZMod.val_natCast,ZMod.val_natCast] at remainder
    apply Fin.ext
    exact (Nat.mod_add_div u.val n).symm.trans
      ((congrArg₂ (· + ·) remainder (congrArg (n * ·) h)).trans (Nat.mod_add_div v.val n))

theorem reduced_rejection (a : Coeff) (z : Scalar) (choose : Scalar → ProbComp Scalar) :
    Pr{let b ← reducedChallenge <$> ($ᵗ ChallengeDraw); let ea ← choose b}[
      (Slot.once a z).plan ⟨b,ea⟩ = .reply none] ≤ 2 / (2^521 : Nat) := by
  rw [rejection_eq,prEvent_map]
  exact (mul_le_of_le_one_left' (prEvent_le_one _)).trans (reduced_hit _)

variable {q : Nat}

/-- The continuation chooses the second weighted challenge after seeing
    the first answer. It can use both responses to guess the key. -/
structure Strategy where
  weight : Scalar → Scalar → Scalar
  guess : Scalar → Scalar → Scalar → Scalar

def sibling (i : Fin q) (a : Coeff) (p : Strategy) (b : Scalar) : Player q := do
  let some z ← OracleSpec.query (spec := (Fin q × Coeff) →ₒ Option Scalar) (i,a)
    | return 0
  let r : Coeff := ⟨b,p.weight z b⟩
  let some w ← OracleSpec.query (spec := (Fin q × Coeff) →ₒ Option Scalar) (i,r)
    | return 0
  return p.guess z b w

/-- In this comparison the secret-key signer always gives the second
    answer, even when the two bindings coincide. -/
def unrestricted (x : Scalar) (uv : Scalar × Scalar) (a : Coeff) (p : Strategy)
    (b : Scalar) : Scalar :=
  let z := a.share x uv
  let r : Coeff := ⟨b,p.weight z b⟩
  p.guess z b (r.share x uv)

theorem sibling_eq (x : Scalar) (uv : Fin q → Scalar × Scalar) (i : Fin q)
    (a : Coeff) (p : Strategy) (b : Scalar) :
    let z := a.share x (uv i)
    (Slot.once a z).plan ⟨b,p.weight z b⟩ ≠ .reply none →
    sign x uv (sibling i a p b) (fun _ => .unused) = unrestricted x (uv i) a p b := by
  intro z ok
  simp only [sibling,sign,play,construct_query_bind,Slot.plan,pure_bind,
    Function.update_self,construct_pure]
  by_cases h : b = a.b
  · subst b
    rw [fixed] at ok
    have same : p.weight z a.b = a.ea := by
      by_contra bad
      simp [bad] at ok
    have eq : (⟨a.b,p.weight z a.b⟩ : Coeff) = a := by rw [same]
    unfold z at eq
    simp [unrestricted,eq]
    rfl
  simp [h,unrestricted]
  rfl

def loss (x : Scalar) (uv : Fin q → Scalar × Scalar) (i : Fin q)
    (a : Coeff) (p : Strategy) (draw : ProbComp Scalar) : ℝ≥0∞ :=
  Pr{let b ← draw}[unrestricted x (uv i) a p b = x] -
    Pr{let b ← draw}[(simulateQ (logs (x • generator) (publish ∘ uv))
      (solve (sibling i a p b) (fun _ => .unused))).run = (x,List.ofFn uv)]

/-- For any binding law the only additional loss in this two-request
    game is a conflicting equation. The solver still uses at most 2q
    queries by solver_cost, including recovery of the unused pairs. -/
theorem sibling_bound (x : Scalar) (uv : Fin q → Scalar × Scalar) (i : Fin q)
    (a : Coeff) (p : Strategy) (draw : ProbComp Scalar) :
    let z := a.share x (uv i)
    loss x uv i a p draw ≤
      Pr{let b ← draw}[(Slot.once a z).plan ⟨b,p.weight z b⟩ = .reply none] := by
  intro z
  rw [loss,tsub_le_iff_left]
  refine le_trans ?_ (prEvent_or_le draw _ _)
  apply prEvent_mono
  intro b win
  refine or_iff_not_imp_right.mpr fun ok => ?_
  have eq := sibling_eq x uv i a p b ok
  have got := (solve_correct x uv (sibling i a p b) (fun _ => .unused)
    (fun _ => trivial)).mpr (eq.trans win)
  simpa [List.finRange,Function.comp_def] using got

theorem uniform_loss (x : Scalar) (uv : Fin q → Scalar × Scalar) (i : Fin q)
    (a : Coeff) (p : Strategy) :
    loss x uv i a p ($ᵗ Scalar) ≤ (n : ℝ≥0∞)⁻¹ := by
  apply (sibling_bound x uv i a p _).trans
  let z := a.share x (uv i)
  simpa only [prEvent_norm] using uniform_rejection a z (fun b => pure (p.weight z b))

theorem reduced_loss (x : Scalar) (uv : Fin q → Scalar × Scalar) (i : Fin q)
    (a : Coeff) (p : Strategy) :
    loss x uv i a p (reducedChallenge <$> ($ᵗ ChallengeDraw)) ≤ 2 / (2^521 : Nat) := by
  apply (sibling_bound x uv i a p _).trans
  let z := a.share x (uv i)
  simpa only [prEvent_norm] using reduced_rejection a z (fun b => pure (p.weight z b))

end
end P521.Spec.Security.MuSig.OMDL.Replay
