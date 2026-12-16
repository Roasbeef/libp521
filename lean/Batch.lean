import Cofactor

namespace P521.Spec.Batch

-- Each item has already passed canonical parsing and packed point decoding.
structure Item where
  key : curve.Point
  nonce : curve.Point
  response : Nat
  challenge : Nat
  weight : Nat

def valid (s : Item) :=
  s.response • generator = s.nonce + s.challenge • s.key

def left (s : Item) := s.weight * s.response

def right (s : Item) :=
  s.weight • s.nonce + ((s.weight*s.challenge)%n) • s.key

def residual (s : Item) :=
  s.response • generator - (s.nonce + s.challenge • s.key)

theorem weighted (s : Item) :
    left s • generator - right s = s.weight • residual s := by
  rw [left,right,residual,reduce_action s.key (all_killed s.key),
      mul_smul,mul_smul,nsmul_sub,nsmul_add]

theorem aggregate (xs : List Item) :
    ((xs.map left).sum%n) • generator - (xs.map right).sum =
      (xs.map (fun s => s.weight • residual s)).sum := by
  rw [reduce_action generator generator_annihilated]
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons,List.sum_cons,add_smul]
    rw [← weighted s, ← ih,add_sub_add_comm]

theorem complete (xs : List Item) (h : ∀ s ∈ xs, valid s) :
    ((xs.map left).sum%n) • generator = (xs.map right).sum := by
  rw [← sub_eq_zero,aggregate]
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.map_cons,List.sum_cons,ih (fun a ha => h a (by simp [ha]))]
    have hs := h s (by simp)
    simp [residual,show s.response • generator = _ from hs]

-- Any nonzero residual has order n. Holding all other terms fixed,
-- at most one canonical weight cancels it.
theorem unique_weight (e rest : curve.Point) (he : e ≠ 0)
    {a b : Nat} (ha : a < n) (hb : b < n)
    (ea : a • e + rest = 0) (eb : b • e + rest = 0) : a = b := by
  let _ : Fact n.Prime := ⟨prime_n⟩
  have order : addOrderOf e = n := addOrderOf_eq_prime (all_killed e) he
  have aux (u v : Nat) (hu : u < n) (huv : u • e = v • e) : u ≤ v := by
    by_contra! h
    have hz : (u-v) • e = 0 := by
      apply add_right_cancel (b := v • e)
      rw [← add_smul,Nat.sub_add_cancel h.le,zero_add,huv]
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rw [order] at hd
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt h) (lt_of_le_of_lt (Nat.sub_le _ _) hu) hd
  have eq := add_right_cancel (ea.trans eb.symm)
  exact Nat.le_antisymm (aux a b ha eq) (aux b a hb eq.symm)

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.aggregate, ``P521.Spec.Batch.complete,
      ``P521.Spec.Batch.unique_weight] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
