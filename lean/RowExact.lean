import BatchInput
import HDPoint

namespace P521.Spec.Batch

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

-- Both lifts use the same square root and select the supplied parity.
theorem packed_represents (bs : Bytes) (q : curve.Point) (h : packedPoint bs q) :
    represents (packedTriple bs).coords q := by
  obtain ⟨x,y,ns,rfl,hx,parity⟩ := h
  have small : x.val < p := modulus_eq ▸ x.val_lt
  have numX : num (be 66 x.val) = num bs % 2^527 :=
    (Triple.num_be _ _ (lt_trans small (by decide))).trans hx.symm
  have rep := (Triple.parent_lift x y ns).2
  simp only [numX,parity] at rep
  simp only [packedTriple,rep]

-- Weighting takes place after parsing. The same lifted points and
-- scalars therefore witness the individual equation for any weight.
theorem prepare_exact (sp : Profile) (pk m r s : Bytes) (width : r.size = 66)
    (weight : Nat) :
    match prepare sp pk m r s with
    | none => ¬Triple.accepts sp pk m r s
    | some row => ∃ key nonce : curve.Point,
        represents row.key.coords key ∧ represents row.nonce.coords nonce ∧
        row.response < n ∧ row.challenge < n ∧
        (Triple.accepts sp pk m r s ↔ valid ⟨key,nonce,row.response,row.challenge,weight⟩) := by
  unfold prepare
  by_cases good : num s < n ∧ liftable pk ∧ liftable r
  · rw [ite_eq_left good]
    obtain ⟨key,hk⟩ := (liftable_iff pk).mp good.2.1
    obtain ⟨nonce,hr⟩ := (liftable_iff r).mp good.2.2
    exact ⟨key,nonce,packed_represents pk key hk,packed_represents r nonce hr,
      good.1,Nat.mod_lt _ prime_n.pos,row_iff sp pk m r s width
        ⟨key,nonce,num s,hash sp "schnorr/challenge" [r,pk,m],weight⟩ hk hr rfl good.1 rfl⟩
  · rw [ite_eq_right good]
    exact prepare_rejects sp pk m r s good

end P521.Spec.Batch

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Batch.packed_represents, ``P521.Spec.Batch.prepare_exact] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
