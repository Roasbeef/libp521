import BucketModel
import Buckets
import PointBridge

namespace P521.Spec.Batch

set_option maxHeartbeats 2000000

variable {α : Type} (scalar : α → Nat) (point : α → Triple) (value : α → curve.Point)

def shifted (xs : List α) (j : Nat) : List Term :=
  xs.map fun x => (scalar x / 16^j, value x)

def holds (slot : Option Triple) (p : curve.Point) : Prop :=
  match slot with
  | none => p = 0
  | some a => represents a.coords p

theorem slots_correct (xs : List α) (j i : Nat) (hi : i ≠ 0)
    (ok : ∀ x ∈ xs, represents (point x).coords (value x)) :
    holds (xs.foldl (insertTerm scalar point j) (fun _ => none) i)
      (bucket (digits (shifted scalar value xs j)) i) := by
  induction xs using List.reverseRecOn with
  | nil => simp [holds,bucket,digits,shifted]
  | append_singleton xs t ih =>
    have prev := ih (fun x hx => ok x (by simp [hx]))
    have valid := ok t (by simp)
    let b := xs.foldl (insertTerm scalar point j) (fun _ => none)
    let q := bucket (digits (shifted scalar value xs j)) i
    change holds (b i) q at prev
    have step : bucket (digits (shifted scalar value (xs ++ [t]) j)) i =
        q + if scalar t / 16^j % 16 = i then value t else 0 := by
      simp [q,bucket,digits,shifted]
    rw [step,List.foldl_append,List.foldl_cons,List.foldl_nil]
    by_cases eq : scalar t / 16^j % 16 = i
    · simp only [insertTerm,eq,hi,ne_eq,not_true_eq_false,or_self,ite_false,ite_true]
      change holds (some (match b i with | none => point t | some a => a.sum (point t))) _
      cases hb : b i with
      | none =>
        rw [hb] at prev
        have zero : q = 0 := prev
        rw [zero,zero_add]
        exact valid
      | some a =>
        rw [hb] at prev
        exact Triple.sum_correct a _ prev valid
    · simpa only [insertTerm,eq,ne_eq,not_false_eq_true,or_true,ite_true,ite_false,add_zero] using prev


private theorem origin : represents (Triple.coords ⟨0,1,0⟩) 0 := by
  refine ⟨1,one_ne_zero,?_⟩
  simp [Triple.coords,Projective.scale,xyz]

-- At every step the accumulator plus the remaining sweep equals
-- the full sum. A zero running sum contributes nothing, even when
-- an occupied bucket cancelled the previous running sum.
theorem walk_correct (b : Slots) (ds : List Digit) (a : Triple) (p : curve.Point)
    (init : represents a.coords p) (ok : ∀ i, i ≠ 0 → holds (b i) (bucket ds i))
    (i : Nat) (hi : i ≤ 15) :
    ∃ r q : curve.Point, represents (walk b a i).1.coords r ∧
      represents (walk b a i).2.coords q ∧
      q + sweep ds (15-i) r = p + sweep ds 15 0 := by
  induction i with
  | zero => exact ⟨0,p,origin,init,rfl⟩
  | succ i ih =>
    obtain ⟨r,q,run,acc,eq⟩ := ih (by omega)
    let next := match b (15-i) with
      | none => (walk b a i).1
      | some t => (walk b a i).1.sum t
    let u := r + bucket ds (15-i)
    have rep : represents next.coords u := by
      have slot := ok (15-i) (by omega)
      unfold next u
      cases hb : b (15-i) with
      | none =>
        rw [hb] at slot
        rw [show bucket ds (15-i) = 0 from slot,add_zero]
        exact run
      | some t =>
        rw [hb] at slot
        exact Triple.sum_correct _ _ run slot
    refine ⟨u,q+u,rep,?_,?_⟩
    · change represents (if next.z = 0 then (walk b a i).2 else (walk b a i).2.sum next).coords _
      split
      · rename_i zero
        have inf : u = 0 := (infinity_test rep).mp (by simp [Triple.coords,zero])
        rw [inf,add_zero]
        exact acc
      exact Triple.sum_correct _ _ acc rep
    · rw [← eq,add_assoc]
      have step : 15-i = (15-(i+1))+1 := by omega
      conv => rhs; arg 2; rw [step,sweep,← step]


-- After i windows the remaining scalar suffix is 131-i digits long.
-- Dropping it leaves exactly the input to the abstract MSM.
theorem scan_prefix (xs : List α) (ok : ∀ x ∈ xs, represents (point x).coords (value x))
    (i : Nat) (bound : i ≤ 131) :
    represents (scan scalar point xs i).coords (msm i (shifted scalar value xs (131-i))) := by
  induction i with
  | zero => exact origin
  | succ i ih =>
    let j := 130-i
    let ts := shifted scalar value xs j
    let b := xs.foldl (insertTerm scalar point j) (fun _ => none)
    let q := scan scalar point xs i
    have prev : represents q.coords (msm i (high ts)) := by
      have eq : high ts = shifted scalar value xs (131-i) := by
        rw [show 131-i = j+1 by unfold j; omega]
        simp [high,ts,shifted,Nat.div_div_eq_div_mul,pow_succ,Function.comp_def]
      rw [eq]
      exact ih (by omega)
    have start : represents (if j = 130 then q else q.twice.twice.twice.twice).coords
        (16 • msm i (high ts)) := by
      split
      · have zero : i = 0 := by unfold j at *; omega
        rw [zero,msm,nsmul_zero]
        rw [zero,msm] at prev
        exact prev
      · have dbl := Triple.twice_correct _ (Triple.twice_correct _
          (Triple.twice_correct _ (Triple.twice_correct _ prev)))
        simpa only [← mul_smul,show 2*(2*(2*2)) = (16 : Nat) by rfl] using dbl
    obtain ⟨r,p,_,out,eq⟩ := walk_correct b (digits ts) _ _ start
      (fun k hk => slots_correct scalar point value xs j k hk ok) 15 (by decide)
    rw [Nat.sub_self,sweep,add_zero] at eq
    rw [eq] at out
    rw [show 131-(i+1) = j by unfold j; omega,msm]
    rw [scan]
    exact out

theorem scan_correct (xs : List α) (ok : ∀ x ∈ xs, represents (point x).coords (value x))
    (small : ∀ x ∈ xs, scalar x < n) :
    represents (scan scalar point xs 131).coords
      ((xs.map fun x => scalar x • value x).sum) := by
  have h := scan_prefix scalar point value xs ok 131 (by decide)
  rw [msm_correct] at h
  · simpa [total,shifted,Function.comp_def] using h
  intro t ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  simpa using lt_trans (small x hx) (by decide : n < 16^131)

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.slots_correct, ``P521.Spec.Batch.walk_correct,
      ``P521.Spec.Batch.scan_prefix, ``P521.Spec.Batch.scan_correct] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
