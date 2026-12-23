import MuSigAGMDraw
import MuSigBindingCollision

/-!
The roster and a menu of possible signing rows precede the roster
weights. A row chosen after the draw can cancel a nonce coordinate
either identically or by hitting a root of a nonzero linear form.
In the first case its binding determines its contribution to the key
equation whenever the first nonce coefficient is nonzero.
-/
namespace P521.Spec.Security.MuSig.AffineFork

open OracleComp OMDL SchnorrCurve WeightFork
open scoped ENNReal

/-- A nonzero slope needs at most one particular reduced residue,
    regardless of the number of positions in the roster. -/
theorem reduced_zero_bound {k : Nat} (β : Weights k) (ne : β ≠ 0) :
    Pr{let w ← reducedDraw k}[coeff β w = 0] ≤ Binding.rate := by
  let : SampleableType (Fin k → ChallengeDraw) := SampleableType.ofFintype _
  rw [reducedDraw,prEvent_map]
  exact root_bound reducedChallenge Binding.rate Replay.reduced_hit β ne

end P521.Spec.Security.MuSig.AffineFork

namespace P521.Spec.Security.MuSig.AGM.Menu

open OracleComp SchnorrCurve OMDL WeightFork
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {q k m : Nat}

variable (keys : Fin k → Form q) (menu : Fin m → Coeff)

private def slope (i : Fin q) (u : Fin m) : Weights k :=
  fun l => (keys l).second i - (keys l).first i * (menu u).b

private theorem weighted_slope (i : Fin q) (u : Fin m) (w : Weights k) :
    AffineFork.coeff (slope keys menu i u) w =
      (Form.weighted keys w).second i - (Form.weighted keys w).first i * (menu u).b := by
  simp only [Form.weighted,AffineFork.coeff,slope,mul_sub,Finset.sum_sub_distrib,
    Finset.sum_mul,mul_assoc]

/-- Choose one row per slot before the weights. A slot with no identity
    needs no representative when the weighted first coefficient vanishes. -/
private theorem representative
    (unique : ∀ u v, (menu u).b = (menu v).b → (menu u).ea = (menu v).ea)
    (i : Fin q) :
    ∃ c : Coeff, ∀ u, slope keys menu i u = 0 → ∀ w : Weights k,
      (Form.weighted keys w).first i ≠ 0 → c.ea = (menu u).ea := by
  by_cases fit : ∃ v, slope keys menu i v = 0
  · obtain ⟨v,hv⟩ := fit
    refine ⟨menu v,fun u hu w nz => unique v u (mul_left_cancel₀ nz ?_)⟩
    have eq := (weighted_slope keys menu i v w).symm.trans
      ((congrArg (fun β => AffineFork.coeff β w) (hv.trans hu.symm)).trans
        (weighted_slope keys menu i u w))
    exact sub_right_inj.mp eq
  exact ⟨⟨0,0⟩,fun u hu => (fit ⟨u,hu⟩).elim⟩

/-- Only rows that contribute to the key equation need to come from
    the menu. Their assignment to nonce slots may depend on the draw. -/
private theorem menu_bound (law : ProbComp (Weights k)) (ρ : ℝ≥0∞)
    (root : ∀ β : Weights k, β ≠ 0 → Pr{let w ← law}[AffineFork.coeff β w = 0] ≤ ρ)
    (keys : Fin k → Form q) (j : Fin k) (honest : keys j = Form.honest)
    (menu : Fin m → Coeff)
    (unique : ∀ u v, (menu u).b = (menu v).b → (menu u).ea = (menu v).ea) :
    Pr{let w ← law}[∃ a : Single.Rows q,
      (∀ i, (Form.weighted keys w).first i ≠ 0 → ∃ u, a i = menu u) ∧
      ∀ i, residual (Form.weighted keys w) a i = 0] ≤
        (↑(q*m) + 1) * ρ := by
  choose fixed agree using representative keys menu unique
  let β := fun l => residual (keys l) fixed none
  have unit : β j = 1 := by simp [β,honest,residual,Form.honest]
  have key := root β (fun h => one_ne_zero (unit.symm.trans (congrFun h j)))
  let bad := fun (p : Fin q × Fin m) (w : Weights k) =>
    slope keys menu p.1 p.2 ≠ 0 ∧ AffineFork.coeff (slope keys menu p.1 p.2) w = 0
  have one (p : Fin q × Fin m) : Pr{let w ← law}[bad p w] ≤ ρ := by
    by_cases h : slope keys menu p.1 p.2 = 0
    · simp [bad,h]
    refine le_trans ?_ (root _ h)
    exact prEvent_mono _ _ _ (fun _ hit => hit.2)
  have union := prEvent_exists_le_card_mul law bad one
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at union
  conv_rhs => rw [add_mul,one_mul,add_comm]
  refine le_trans (prEvent_le_prEvent_add_prEvent_of_imp _ ?_) (add_le_add key union)
  rintro w ⟨a,mem,dep⟩ clean
  change AffineFork.coeff (fun l => residual (keys l) fixed none) w = 0
  rw [← weighted_key,← dep none]
  simp only [residual]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases nz : (Form.weighted keys w).first i = 0
  · simp [nz]
  obtain ⟨u,hu⟩ := mem i nz
  have hit : AffineFork.coeff (slope keys menu i u) w = 0 := by
    rw [weighted_slope,← hu]
    exact dep (some i)
  have zero : slope keys menu i u = 0 := by
    by_contra ne
    exact clean ⟨(i,u),ne,hit⟩
  rw [hu,agree i u zero w nz]

/-- Charge one reduced residue per nonzero slot and menu slope,
    plus one for the key equation. -/
theorem reduced_weight_menu_bound (keys : Fin k → Form q) (j : Fin k) (honest : keys j = Form.honest)
    (menu : Fin m → Coeff)
    (unique : ∀ u v, (menu u).b = (menu v).b → (menu u).ea = (menu v).ea) :
    Pr{let w ← reducedDraw k}[∃ a : Single.Rows q,
      (∀ i, (Form.weighted keys w).first i ≠ 0 → ∃ u, a i = menu u) ∧
      ∀ i, residual (Form.weighted keys w) a i = 0] ≤
        (↑(q*m) + 1) * Binding.rate := by
  exact menu_bound _ _ AffineFork.reduced_zero_bound keys j honest menu unique

theorem weight_menu_bound (keys : Fin k → Form q) (j : Fin k) (honest : keys j = Form.honest)
    (menu : Fin m → Coeff)
    (unique : ∀ u v, (menu u).b = (menu v).b → (menu u).ea = (menu v).ea) :
    Pr{let w ← reducedDraw k}[∃ a : Single.Rows q,
      (∀ i, (Form.weighted keys w).first i ≠ 0 → ∃ u, a i = menu u) ∧
      ∀ i, residual (Form.weighted keys w) a i = 0] ≤
        (↑(q*m) + 1) * (n : ℝ≥0∞)⁻¹ + ↑k * drawEpsilon := by
  have gap := WeightFork.reduced_bound (k := k) pure (fun w => ∃ a : Single.Rows q,
    (∀ i, (Form.weighted keys w).first i ≠ 0 → ∃ u, a i = menu u) ∧
    ∀ i, residual (Form.weighted keys w) a i = 0)
  simp only [bind_pure] at gap
  refine gap.trans (add_le_add ?_ le_rfl)
  exact menu_bound _ _ AffineFork.uniform_root_bound keys j honest menu unique

end
end P521.Spec.Security.MuSig.AGM.Menu
