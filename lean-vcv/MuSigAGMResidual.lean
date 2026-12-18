import MuSigAGMPoints
import MuSigAGMCoordinates

/-!
Eliminate the first scalar of each nonce pair with its signing row.
The remaining equation is the first row of Lemma 3 of Nick, Ruffing
and Seurin (ePrint 2020/1261), in additive notation. Its coordinates
are the key scalar and one scalar per pair. We can omit any coordinate
whose coefficient is nonzero when completing the system.
-/
namespace P521.Spec.Security.MuSig.AGM

open OMDL SchnorrCurve OracleComp OracleSpec
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {q : Nat}

/-- The key coefficient is η. The remaining coefficients are ζᵢ.
    Each signing row has the form zᵢ = uᵢ + bᵢ vᵢ + (ea)ᵢ x. -/
def residual (f : Form q) (a : Fin q → Coeff) : Option (Fin q) → Scalar
  | none => f.key - ∑ i, f.first i * (a i).ea
  | some i => f.second i - f.first i * (a i).b

def rhs (f : Form q) (s : Scalar) (z : Fin q → Scalar) : Scalar :=
  s - f.constant - ∑ i, f.first i * z i

theorem eliminate (f : Form q) (a : Fin q → Coeff) (x : Scalar)
    (uv : Fin q → Scalar × Scalar) (s : Scalar) (z : Fin q → Scalar)
    (eq : f.eval x uv = s) (rows : ∀ i, z i = (a i).share x (uv i)) :
    rhs f s z = ∑ j, residual f a j * coords x uv j := by
  rw [rhs,← eq,Form.eval,Fintype.sum_option]
  simp only [residual,coords,rows,Coeff.share,sub_mul,Finset.sum_mul]
  have each (i : Fin q) :
      f.first i * (uv i).1 + f.second i * (uv i).2 -
        f.first i * ((uv i).1 + (a i).b * (uv i).2 + (a i).ea * x) =
      (f.second i * (uv i).2 - f.first i * (a i).b * (uv i).2) -
        f.first i * (a i).ea * x := by ring
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => each i)
  simp only [Finset.sum_sub_distrib] at total ⊢
  linear_combination total

/-- A zero residual means the signature row is a linear combination
    of the signing rows. The coefficients of the first nonce points
    determine that combination uniquely. -/
theorem dependent_iff (f : Form q) (a : Fin q → Coeff) :
    (∀ j, residual f a j = 0) ↔
    ∃ w : Fin q → Scalar, f.key = ∑ i, w i * (a i).ea ∧
      (∀ i, f.first i = w i) ∧ (∀ i, f.second i = w i * (a i).b) := by
  constructor
  · intro h
    exact ⟨f.first,sub_eq_zero.mp (h none),fun _ => rfl,
      fun i => sub_eq_zero.mp (h (some i))⟩
  · rintro ⟨w,k,u,v⟩
    rintro (_|i)
    · simp [residual,k,u]
    simp [residual,v,u]

abbrev Vector (q : Nat) := Option (Fin q) → Scalar

/-- Pick a nonzero coefficient from the public row. For a dependent
    row we still run the same bounded algorithm, without a success claim. -/
def pivot (r : Vector q) : Option (Fin q) :=
  let good := Finset.univ.filter fun i : Fin q => r (some i) ≠ 0
  if h : good.Nonempty then some (good.min' h) else none

theorem pivot_ne (r : Vector q) (ok : ∃ j, r j ≠ 0) : r (pivot r) ≠ 0 := by
  let good := Finset.univ.filter fun i : Fin q => r (some i) ≠ 0
  by_cases h : good.Nonempty
  · rw [pivot,dite_eq_left h]
    exact (Finset.mem_filter.mp (good.min'_mem h)).2
  rw [pivot,dite_eq_right h]
  obtain ⟨_|i,nz⟩ := ok
  · exact nz
  exact (h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩).elim

def restore (r : Vector q) (y : Scalar) (p : Option (Fin q)) (known : Vector q) :
    Vector q :=
  Function.update known p
    ((y - ∑ j ∈ Finset.univ.erase p, r j * known j) / r p)

theorem restore_exact (r w known : Vector q) (y : Scalar) (p : Option (Fin q))
    (nz : r p ≠ 0) (eq : y = ∑ j, r j * w j) (same : ∀ j, j ≠ p → known j = w j) :
    restore r y p known = w := by
  funext j
  by_cases h : j = p
  · subst j
    have agree : ∑ j ∈ Finset.univ.erase p, r j * known j =
        ∑ j ∈ Finset.univ.erase p, r j * w j :=
      Finset.sum_congr rfl fun j hj => by rw [same j (Finset.mem_erase.mp hj).1]
    rw [restore,Function.update_self,agree,eq,← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      add_sub_cancel_right,mul_div_cancel_left₀ _ nz]
  rw [restore,Function.update_of_ne h,same j h]

def reconstruct (a : Fin q → Coeff) (z : Fin q → Scalar) (w : Vector q) : Solution :=
  (w none,List.ofFn fun i =>
    (z i - (a i).ea * w none - (a i).b * w (some i),w (some i)))

def finish (f : Form q) (s : Scalar) (a : Fin q → Coeff) (z : Fin q → Scalar) :
    DLog q Solution :=
  let r := residual f a
  let p := pivot r
  (fun known => reconstruct a z (restore r (rhs f s z) p known)) <$> readOthers p

theorem finish_cost (f : Form q) (s : Scalar) (a : Fin q → Coeff) (z : Fin q → Scalar) :
    (finish f s a z).IsQueryBoundP (fun _ => True) q := by
  simp only [finish,isQueryBoundP_map_iff]
  exact readOthers_cost _

theorem finish_correct (f : Form q) (a : Fin q → Coeff) (x : Scalar)
    (uv : Fin q → Scalar × Scalar) (s : Scalar) (z : Fin q → Scalar)
    (eq : f.eval x uv = s) (rows : ∀ i, z i = (a i).share x (uv i))
    (full : ∃ j, residual f a j ≠ 0) :
    (simulateQ (logs (x • generator) (publish ∘ uv)) (finish f s a z)).run =
      (x,List.ofFn uv) := by
  simp only [finish,simulateQ_map,Id.run_map]
  rw [restore_exact _ _ _ _ _ (pivot_ne _ full) (eliminate f a x uv s z eq rows)
    (readOthers_correct x uv _)]
  simp [reconstruct,coords,rows,Coeff.share]

end
end P521.Spec.Security.MuSig.AGM
