import MuSigAGMDraw
import MuSigAGMOrder

/-!
Fix the roster weights, the nonce representation and a table of signing
coefficients before the challenge. The peer may still pick a different
entry for each slot after reading the challenge. A union bound over the
slots and entries avoids enumerating all assignments.
-/
namespace P521.Spec.Security.MuSig.AGM.Menu

open OracleComp OMDL OMDL.Binding SchnorrCurve
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048
variable {q k m : Nat}

def Dependent (f : Form q) (menu : Fin m → Coeff) : Prop :=
  ∃ pick : Fin q → Fin m, ∀ i, residual f (menu ∘ pick) i = 0

private def root (nonce key : Form q) (menu : Fin m → Coeff)
    (ij : Fin q × Fin m) (e : Scalar) : Prop :=
  let row := fun _ : Fin q => menu ij.2
  let b := residual key row (some ij.1)
  b ≠ 0 ∧ residual nonce row (some ij.1) + e * b = 0

private theorem roots_bound (nonce key : Form q) (menu : Fin m → Coeff) :
    Pr{let u ← $ᵗ ChallengeDraw}[∃ ij, root nonce key menu ij (reducedChallenge u)] ≤
      ↑(q*m) * rate := by
  have card : Fintype.card (Fin q × Fin m) = q*m := by simp
  conv_rhs => rw [← card]
  refine prEvent_exists_le_card_mul _ (fun ij u => root nonce key menu ij
    (reducedChallenge u)) fun ij => ?_
  let row := fun _ : Fin q => menu ij.2
  refine le_trans ?_ (OMDL.Replay.reduced_hit
    (-residual nonce row (some ij.1) / residual key row (some ij.1)))
  apply prEvent_mono
  rintro u ⟨nz,eq⟩
  exact (eq_div_iff nz).mpr (eq_neg_of_add_eq_zero_right eq)

private def Fits (f : Form q) (a : Single.Rows q) : Prop :=
  ∀ i, residual f a (some i) = 0

/-- For any point with both nonce coordinates matched, the key
    residual is independent of which matching entries were used. -/
private theorem agree (f : Form q) {menu : Fin m → Coeff}
    (unique : ∀ i j, (menu i).b = (menu j).b → (menu i).ea = (menu j).ea)
    {p r : Fin q → Fin m} (hp : Fits f (menu ∘ p)) (hr : Fits f (menu ∘ r)) :
    residual f (menu ∘ p) none = residual f (menu ∘ r) none := by
  simp only [residual]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f.first i = 0
  · simp [h]
  exact congrArg (f.first i * ·) (unique (p i) (r i)
    (mul_left_cancel₀ h ((sub_eq_zero.mp (hp i)).symm.trans (sub_eq_zero.mp (hr i)))))

/-- A dependence at any challenge outside the slot exceptions must
    simultaneously fit the nonce and the weighted key. -/
private theorem fits_both (nonce : Form q) (keys : Fin k → Form q)
    (w : WeightFork.Weights k) (t e : Scalar) (menu : Fin m → Coeff)
    (safe : ¬ ∃ ij, root nonce (Form.weighted keys w) menu ij e)
    {p : Fin q → Fin m} (dep : ∀ i, residual (nonce.signature keys w t e) (menu ∘ p) i = 0) :
    Fits nonce (menu ∘ p) ∧ Fits (Form.weighted keys w) (menu ∘ p) := by
  simp only [signature_residual] at dep
  have fit : Fits (Form.weighted keys w) (menu ∘ p) :=
    fun i => by
      by_contra nz
      exact safe ⟨(i,p i),nz,dep (some i)⟩
  exact ⟨fun i => by simpa [fit i] using dep (some i),fit⟩

/-- Given a weighted key that cannot be explained by the table, at
    most one further challenge can explain the signature. -/
theorem challenge_menu_bound (nonce : Form q) (keys : Fin k → Form q)
    (w : WeightFork.Weights k) (t : Scalar) (menu : Fin m → Coeff)
    (unique : ∀ i j, (menu i).b = (menu j).b → (menu i).ea = (menu j).ea)
    (indep : ¬ Dependent (Form.weighted keys w) menu) :
    Pr{let u ← $ᵗ ChallengeDraw}[
      Dependent (nonce.signature keys w t (reducedChallenge u)) menu] ≤
        ↑(q*m) * rate + rate := by
  let key := Form.weighted keys w
  let fits := fun p : Fin q → Fin m => Fits nonce (menu ∘ p) ∧ Fits key (menu ∘ p)
  suffices target : ∃ c : Scalar, ∀ e, Dependent (nonce.signature keys w t e) menu →
      (∃ ij, root nonce key menu ij e) ∨ e = c by
    obtain ⟨c,h⟩ := target
    refine le_trans ?_ (add_le_add (roots_bound nonce key menu) (OMDL.Replay.reduced_hit c))
    refine le_trans ?_ (prEvent_or_le _ _ _)
    exact prEvent_mono _ _ _ fun u => h (reducedChallenge u)
  by_cases existsFit : ∃ p, fits p
  · obtain ⟨r,nr,kr⟩ := existsFit
    have nz : residual key (menu ∘ r) none ≠ 0 := by
      intro eq
      exact indep ⟨r,fun | none => eq | some i => kr i⟩
    refine ⟨-residual nonce (menu ∘ r) none / residual key (menu ∘ r) none,?_⟩
    rintro e ⟨p,dep⟩
    apply or_iff_not_imp_left.mpr
    intro safe
    obtain ⟨np,kp⟩ := fits_both nonce keys w t e menu safe dep
    have eq := dep none
    rw [signature_residual,agree nonce unique np nr,agree key unique kp kr] at eq
    exact (eq_div_iff nz).mpr (eq_neg_of_add_eq_zero_right eq)
  refine ⟨0,?_⟩
  rintro e ⟨p,dep⟩
  exact Or.inl (by
    by_contra safe
    exact existsFit ⟨p,fits_both nonce keys w t e menu safe dep⟩)

end
end P521.Spec.Security.MuSig.AGM.Menu
