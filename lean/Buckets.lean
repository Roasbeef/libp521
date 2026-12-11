import Batch

namespace P521.Spec.Batch

-- Each window assigns a point to one bucket. Starting at the largest
-- digit, add the running sum once after each bucket enters it.
abbrev Digit := Fin 16 × curve.Point

def bucket (xs : List Digit) (i : Nat) :=
  (xs.map fun x => if x.1.val = i then x.2 else 0).sum

def sweep (xs : List Digit) : Nat → curve.Point → curve.Point
  | 0, _ => 0
  | i+1, r =>
    let next := r + bucket xs (i+1)
    next + sweep xs i next

def below (xs : List Digit) (i : Nat) :=
  (xs.map fun x => if x.1.val ≤ i then x.1.val • x.2 else 0).sum

theorem step (xs : List Digit) (i : Nat) :
    below xs (i+1) = (i+1) • bucket xs (i+1) + below xs i := by
  induction xs with
  | nil => simp [below,bucket]
  | cons x xs ih =>
    unfold below bucket at *
    simp only [List.map_cons,List.sum_cons,ih,nsmul_add]
    by_cases h : x.1.val = i+1
    · simp [h]
      abel
    · have same : x.1.val ≤ i+1 ↔ x.1.val ≤ i := by omega
      simp [h,same]
      abel

-- The incoming running sum contributes once for each remaining bucket.
theorem sweep_eq (xs : List Digit) (i : Nat) (r : curve.Point) :
    sweep xs i r = i • r + below xs i := by
  induction i generalizing r with
  | zero =>
    have h : ∀ x : Digit, (if x.1.val ≤ 0 then x.1.val • x.2 else 0) = 0 := by
      intro x
      split
      · simp [show x.1.val = 0 by omega]
      · rfl
    simp only [sweep,below,h]
    simp
  | succ i ih =>
    rw [sweep,ih,step,nsmul_add,succ_nsmul,succ_nsmul]
    abel

abbrev Term := Nat × curve.Point

def digits (xs : List Term) : List Digit :=
  xs.map fun x => (⟨x.1%16,by omega⟩,x.2)

def high (xs : List Term) : List Term :=
  xs.map fun x => (x.1/16,x.2)

def total (xs : List Term) := (xs.map fun x => x.1 • x.2).sum

def msm : Nat → List Term → curve.Point
  | 0, _ => 0
  | i+1, xs => 16 • msm i (high xs) + sweep (digits xs) 15 0

theorem split_window (xs : List Term) :
    16 • total (high xs) + below (digits xs) 15 = total xs := by
  induction xs with
  | nil => simp [high,total,below,digits]
  | cons x xs ih =>
    have h : x.1%16 ≤ 15 := by omega
    unfold high total below digits at *
    simp only [List.map_cons,List.sum_cons,nsmul_add,h,↓reduceIte]
    rw [add_add_add_comm,ih,← mul_smul,← add_smul,Nat.div_add_mod]

theorem msm_correct (i : Nat) (xs : List Term)
    (h : ∀ x ∈ xs, x.1 < 16^i) : msm i xs = total xs := by
  induction i generalizing xs with
  | zero =>
    rw [msm,total,eq_comm]
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have hx0 := h x hx
    rw [pow_zero] at hx0
    simp [show x.1 = 0 by omega]
  | succ i ih =>
    have bound : ∀ y ∈ high xs, y.1 < 16^i := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr (by
        simpa [pow_succ] using h x hx)
    rw [msm,ih _ bound,sweep_eq]
    simpa using split_window xs

-- Put the nonce before the key, in the same order as CheckBatchNonConst.
def terms : List Item → List Term
  | [] => []
  | s :: xs => (s.weight,s.nonce) ::
      ((s.weight*s.challenge)%n,s.key) :: terms xs

theorem batch_rhs (xs : List Item) (h : ∀ s ∈ xs, s.weight < n) :
    msm 131 (terms xs) = (xs.map right).sum := by
  have bound : ∀ x ∈ terms xs, x.1 < 16^131 := by
    have hn : n < 16^131 := by decide +kernel
    induction xs with
    | nil => simp [terms]
    | cons s xs ih =>
      intro x hx
      simp only [terms,List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact lt_trans (h s (by simp)) hn
      · exact lt_trans (Nat.mod_lt _ prime_n.pos) hn
      · exact ih (fun a ha => h a (by simp [ha])) x hx
  rw [msm_correct _ _ bound]
  clear h bound
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    unfold total at *
    simp only [terms,List.map_cons,List.sum_cons,ih,right,add_assoc]

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  let deps ← liftCoreM (collectAxioms ``P521.Spec.Batch.batch_rhs)
  let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "Unexpected bucket proof axioms {extra}"
