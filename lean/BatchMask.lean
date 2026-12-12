import BatchBound
import Envelope

namespace P521.Spec.Batch

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

-- The low 521 bits determine the coefficient. The upper seven bits
-- are unconstrained for every successfully sampled value.
theorem sample_iff (w : Draw) (b : Bytes) :
    coefficient b = some w.val.succ ↔ b.size = 66 ∧ num b % 2^521 = w.val.succ := by
  have limit : w.val.succ < n := by have := w.isLt; omega
  constructor
  · intro h
    unfold coefficient at h
    obtain ⟨_,size,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp rest
    refine ⟨?_,Option.some.inj out⟩
    unfold guard at size
    split at size
    · assumption
    contradiction
  rintro ⟨width,low⟩
  simp only [coefficient,width,low,limit,Nat.succ_pos,and_self,guard_true,pure_bind]
  rfl

def sampleEquiv (w : Draw) : Fin 128 ≃ {b : Bytes // coefficient b = some w.val.succ} where
  toFun hi := ⟨be 66 (hi.val * 2^521 + w.val.succ),by
    have bound : w.val.succ < 2^521 := by
      have limit : w.val.succ < n := by have := w.isLt; omega
      exact lt_trans limit (by decide)
    apply (sample_iff w _).mpr
    refine ⟨by simp [be],?_⟩
    rw [Triple.num_be 66 _ (by omega)]
    omega⟩
  invFun b := ⟨num b.val / 2^521,by
    have small := num_bound b.val
    rw [((sample_iff w _).mp b.property).1] at small
    omega⟩
  left_inv hi := by
    apply Fin.ext
    change num (be 66 (hi.val * 2^521 + w.val.succ)) / 2^521 = hi.val
    have limit : w.val.succ < n := by have := w.isLt; omega
    have bound : w.val.succ < 2^521 := lt_trans limit (by decide)
    rw [Triple.num_be 66 _ (by omega)]
    omega
  right_inv b := by
    apply Subtype.ext
    obtain ⟨width,low⟩ := (sample_iff w _).mp b.property
    change be 66 (num b.val / 2^521 * 2^521 + w.val.succ) = b.val
    have back : num b.val / 2^521 * 2^521 + w.val.succ = num b.val := by omega
    rw [back,← width,Triple.be_num]

theorem sample_count (w : Draw) :
    Nat.card {b : Bytes // coefficient b = some w.val.succ} = 128 := by
  rw [← Nat.card_congr (sampleEquiv w),Nat.card_fin]

-- Every position has its own seven discarded bits, even when the
-- same coefficient appears at several indices.
def assignmentEquiv {k : Nat} (w : Fin k → Draw) :
    (Fin k → Fin 128) ≃
      {b : Fin k → Bytes // ∀ i, coefficient (b i) = some (w i).val.succ} :=
    { toFun := fun hi => ⟨fun i => (sampleEquiv (w i) (hi i)).val,
        fun i => (sampleEquiv (w i) (hi i)).property⟩
      invFun := fun b i => (sampleEquiv (w i)).symm ⟨b.val i,b.property i⟩
      left_inv := fun hi => funext fun i => (sampleEquiv (w i)).symm_apply_apply (hi i)
      right_inv := fun b => Subtype.ext (funext fun i =>
        congrArg Subtype.val ((sampleEquiv (w i)).apply_symm_apply ⟨b.val i,b.property i⟩)) }

theorem assignment_count {k : Nat} (w : Fin k → Draw) :
    Nat.card {b : Fin k → Bytes // ∀ i, coefficient (b i) = some (w i).val.succ} = 128^k := by
  rw [← Nat.card_congr (assignmentEquiv w),Nat.card_fun,Nat.card_fin,Nat.card_fin]

def samples {k : Nat} (allow : (Fin k → Draw) → Prop) (b : Fin k → Bytes) :=
  ∃ w, allow w ∧ ∀ i, coefficient (b i) = some (w i).val.succ

theorem samples_count {k : Nat} (allow : (Fin k → Draw) → Prop) :
    Nat.card {b // samples allow b} = Nat.card {w // allow w} * 128^k := by
  let source := {w // allow w} × (Fin k → Fin 128)
  let put : source → {b // samples allow b} := fun p =>
    let raw := assignmentEquiv p.1.val p.2
    ⟨raw.val,p.1.val,p.1.property,raw.property⟩
  have bij : Function.Bijective put := by
    constructor
    · rintro ⟨a,x⟩ ⟨b,y⟩ h
      have eq : (assignmentEquiv a.val x).val = (assignmentEquiv b.val y).val :=
        congrArg Subtype.val h
      have same : a = b := by
        apply Subtype.ext
        funext i
        have left := (assignmentEquiv a.val x).property i
        rw [eq,(assignmentEquiv b.val y).property i] at left
        exact Fin.ext (Nat.succ.inj (Option.some.inj left.symm))
      subst b
      have xy := (assignmentEquiv a.val).injective (Subtype.ext eq)
      rw [xy]
    · rintro ⟨b,w,accepted,raw⟩
      refine ⟨(⟨w,accepted⟩,(assignmentEquiv w).symm ⟨b,raw⟩),?_⟩
      have roundtrip := congrArg Subtype.val ((assignmentEquiv w).apply_symm_apply ⟨b,raw⟩)
      exact Subtype.ext roundtrip
  rw [← Nat.card_congr (Equiv.ofBijective put bij)]
  unfold source
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_fin]

theorem byte_bound {k : Nat} (first : curve.Point) (errors : Fin k → curve.Point)
    (invalid : first ≠ 0 ∨ ∃ i, errors i ≠ 0) :
    Nat.card {b // samples (cancels first errors) b} * (n-1) ≤
      Nat.card {b // samples (fun _ : Fin k → Draw => True) b} := by
  rw [samples_count,samples_count,mul_right_comm]
  have all : Nat.card {w : Fin k → Draw // True} = Nat.card (Fin k → Draw) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))
  rw [all]
  exact Nat.mul_le_mul_right _ (cancellation_bound first errors invalid)

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.sample_iff, ``P521.Spec.Batch.sample_count,
      ``P521.Spec.Batch.assignment_count, ``P521.Spec.Batch.samples_count,
      ``P521.Spec.Batch.byte_bound] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
