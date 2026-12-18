import MuSigAGMResidual
import MuSigChecked

/-!
Use the checked signing interface once. The peer can choose the next
request from all earlier replies. Each slot contributes one equation.
We complete unused or rejected slots privately after the last move.
Their extra equations preserve independence from the released rows.
-/
namespace P521.Spec.Security.MuSig.AGM.Single

open OMDL SchnorrCurve OracleComp OracleSpec
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {q : Nat} {α : Type}

abbrev Requests (q : Nat) (α : Type) :=
  OracleComp ((Fin q × SigningRequest) →ₒ Option Bytes) α
abbrev Rows (q : Nat) := Fin q → Coeff
abbrev Values (q : Nat) := Fin q → Scalar

def blank : Coeff := ⟨0,0⟩

private def pad (a : Rows q) : List (Fin q) → Values q → DLog q (Values q)
  | [],z => pure z
  | i :: is,z => do
    let u ← OracleSpec.query (spec := Linear q →ₒ Scalar) ((a i).request i)
    pad a is (Function.update z i u)

private theorem pad_cost (a : Rows q) (is : List (Fin q)) (z : Values q) :
    (pad a is z).IsQueryBoundP (fun _ => True) is.length := by
  induction is generalizing z with
  | nil => simp [pad]
  | cons i is ih => simp [pad,ih]

private theorem pad_correct (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (a : Rows q) (is : List (Fin q)) (z : Values q)
    (ok : ∀ i, i ∉ is → z i = (a i).share x (uv i)) :
    ∀ i, (simulateQ (logs (x • generator) (publish ∘ uv)) (pad a is z)).run i =
      (a i).share x (uv i) := by
  induction is generalizing z with
  | nil => exact fun i => ok i (by simp)
  | cons i is ih =>
    rw [pad,simulateQ_bind,simulateQ_spec_query,Id.run_bind,share_correct]
    apply ih
    intro j hj
    by_cases h : j = i
    · subst j; rw [Function.update_self]; rfl
    rw [Function.update_of_ne h,ok j (by simp [h,hj])]

/-- Choose a private row for each unused pair after seeing the final
    equation. A nonzero contribution from that pair must survive. -/
def completeRows (f : Form q) (a : Rows q) (owed : Finset (Fin q)) : Rows q :=
  fun i => if i ∈ owed then ⟨if f.second i = 0 then 1 else 0,0⟩ else a i

theorem unused_zero (f : Form q) (a : Rows q) (owed : Finset (Fin q))
    (i : Fin q) (hi : i ∈ owed)
    (zero : residual f (completeRows f a owed) (some i) = 0) :
    f.first i = 0 ∧ f.second i = 0 := by
  by_cases h : f.second i = 0
  · exact ⟨by simpa [residual,completeRows,hi,h] using zero,h⟩
  simp [residual,completeRows,hi,h] at zero

/-- Every coefficient of a private row must be zero in a dependence
    relation. Hence only successful signing rows can explain a loss. -/
theorem dependent_released (f : Form q) (a : Rows q) (owed : Finset (Fin q)) :
    (∀ j, residual f (completeRows f a owed) j = 0) ↔
      ((∀ i ∈ owed, f.first i = 0 ∧ f.second i = 0) ∧ ∀ j, residual f a j = 0) := by
  have same (free : ∀ i ∈ owed, f.first i = 0 ∧ f.second i = 0) :
      residual f (completeRows f a owed) = residual f a := by
    funext j
    cases j with
    | none =>
      simp only [residual]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases mem : i ∈ owed
      · simp [(free i mem).1]
      simp [completeRows,mem]
    | some i =>
      by_cases mem : i ∈ owed
      · simp [residual,(free i mem).1]
      simp [residual,completeRows,mem]
  constructor
  · intro h
    have free := fun i hi => unused_zero f a owed i hi (h (some i))
    exact ⟨free,by rwa [← same free]⟩
  rintro ⟨free,zero⟩
  rwa [same free]

abbrev Transcript (q : Nat) (α : Type) := α × Rows q × Finset (Fin q)

/-- A failed request spends permission but leaves its row outstanding. -/
def history (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p : Requests q α) : Finset (Fin q) → Rows q → Finset (Fin q) → Transcript q α :=
  OracleComp.construct (spec := (Fin q × SigningRequest) →ₒ Option Bytes)
    (C := fun _ => Finset (Fin q) → Rows q → Finset (Fin q) → Transcript q α)
    (fun out _ a owed => (out,a,owed))
    (fun r _ next live a owed =>
      if r.1 ∈ live then
        let cont := next (Checked.answer sp x (uv r.1) r.2) (live.erase r.1)
        match r.2.coefficients sp (x • generator) (publish (uv r.1)) with
        | none => cont a owed
        | some c => cont (Function.update a r.1 c) (owed.erase r.1)
      else next none live a owed) p

theorem history_eq (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p : Requests q α) (read : α → Scalar) (live : Finset (Fin q)) (a : Rows q)
    (owed : Finset (Fin q)) :
    read (history sp x uv p live a owed).1 = Checked.real sp x uv (read <$> p) live := by
  induction p using OracleComp.inductionOn generalizing live a owed with
  | pure d => simp [history,Checked.real]
  | query_bind r k ih =>
    simp only [history,Checked.real,construct_query_bind,map_bind]
    split
    · split <;> exact ih _ _ _ _
    exact ih _ _ _ _

def run (sp : Profile) (X : Point) (pairs : Fin q → Point × Point)
    (report : α → Form q × Scalar) (p : Requests q α) :
    Finset (Fin q) → Rows q → Finset (Fin q) → Values q → DLog q Solution :=
  OracleComp.construct (spec := (Fin q × SigningRequest) →ₒ Option Bytes)
    (C := fun _ => Finset (Fin q) → Rows q → Finset (Fin q) → Values q → DLog q Solution)
    (fun out _ a owed z => do
      let rows := completeRows (report out).1 a owed
      let values ← pad rows owed.toList z
      finish (report out).1 (report out).2 rows values)
    (fun r _ next live a owed z =>
      if r.1 ∈ live then
        match r.2.coefficients sp X (pairs r.1) with
        | none => next none (live.erase r.1) a owed z
        | some c => do
          let u ← OracleSpec.query (spec := Linear q →ₒ Scalar) (c.request r.1)
          next (some (be 66 u.val)) (live.erase r.1)
            (Function.update a r.1 c) (owed.erase r.1) (Function.update z r.1 u)
      else next none live a owed z) p

theorem run_cost (sp : Profile) (X : Point) (pairs : Fin q → Point × Point)
    (report : α → Form q × Scalar) (p : Requests q α)
    (live : Finset (Fin q)) (a : Rows q) (owed : Finset (Fin q)) (z : Values q)
    (free : live ⊆ owed) :
    (run sp X pairs report p live a owed z).IsQueryBoundP (fun _ => True) (owed.card + q) := by
  induction p using OracleComp.inductionOn generalizing live a owed z with
  | pure d =>
    rw [run,construct_pure]
    apply isQueryBoundP_bind
    · simpa using pad_cost (completeRows (report d).1 a owed) owed.toList z
    exact fun _ _ => finish_cost _ _ _ _
  | query_bind r k ih =>
    rw [run,construct_query_bind]
    split
    · rename_i present
      split
      · exact ih _ _ _ _ _ ((Finset.erase_subset _ _).trans free)
      rw [isQueryBoundP_query_bind_iff]
      have pos := Finset.card_pos.mpr ⟨_,free present⟩
      refine ⟨Or.inr (by omega),fun u => ?_⟩
      simp only [ite_true]
      rw [show owed.card + q - 1 = (owed.erase r.1).card + q by
        rw [Finset.card_erase_of_mem (free present)]; omega]
      exact ih _ _ _ _ _ (Finset.erase_subset_erase _ free)
    exact ih _ _ _ _ _ free

def Independent (report : α → Form q × Scalar) (h : Transcript q α) : Prop :=
  ∃ i, residual (report h.1).1 (completeRows (report h.1).1 h.2.1 h.2.2) i ≠ 0

def Equation (report : α → Form q × Scalar) (x : Scalar)
    (uv : Fin q → Scalar × Scalar) (h : Transcript q α) : Prop :=
  (report h.1).1.eval x uv = (report h.1).2

theorem run_correct (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (report : α → Form q × Scalar) (p : Requests q α)
    (live : Finset (Fin q)) (a : Rows q) (owed : Finset (Fin q)) (z : Values q)
    (ok : ∀ i, i ∉ owed → z i = (a i).share x (uv i))
    (eq : Equation report x uv (history sp x uv p live a owed))
    (full : Independent report (history sp x uv p live a owed)) :
    (simulateQ (logs (x • generator) (publish ∘ uv))
      (run sp (x • generator) (publish ∘ uv) report p live a owed z)).run =
      (x,List.ofFn uv) := by
  induction p using OracleComp.inductionOn generalizing live a owed z with
  | pure out =>
    rw [run,construct_pure,simulateQ_bind,Id.run_bind]
    apply finish_correct _ _ _ _ _ _ eq _ full
    apply pad_correct
    intro i hi
    simp only [Finset.mem_toList] at hi
    simp only [completeRows,hi,ite_false,ok i hi]
  | query_bind r k ih =>
    simp only [history,run,construct_query_bind,Function.comp_apply] at eq full ⊢
    by_cases present : r.1 ∈ live
    · simp only [present,ite_true] at eq full ⊢
      have ans := Checked.answer_eq sp x uv r.1 r.2
      rw [ans] at eq full
      cases row : r.2.coefficients sp (x • generator) (publish (uv r.1)) with
      | none =>
        simp only [row,Option.map_none] at eq full
        exact ih _ _ _ _ _ ok eq full
      | some c =>
        simp only [row,Option.map_some] at eq full
        rw [simulateQ_bind,simulateQ_spec_query,Id.run_bind,share_correct]
        refine ih _ _ _ _ _ ?_ eq full
        intro i hi
        by_cases same : i = r.1
        · subst i; simp [Id.run]
        rw [Function.update_of_ne same,Function.update_of_ne same,
          ok i (by simpa [same] using hi)]
    simp only [present,ite_false] at eq full ⊢
    exact ih _ _ _ _ _ ok eq full

end
end P521.Spec.Security.MuSig.AGM.Single
