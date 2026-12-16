import DraftLift
import SignExact

namespace P521.Spec
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem affine_injective : Function.Injective affinePoint := by
  intro p q h
  cases p <;> cases q <;> simp only [affinePoint,J.mk.injEq] at h
  · rfl
  · exact False.elim (zero_ne_one h.2.2)
  · exact False.elim (one_ne_zero h.2.2)
  · obtain ⟨hx,hy,_⟩ := h
    have ex := ZMod.val_injective _ hx
    have ey := ZMod.val_injective _ hy
    cases ex
    cases ey
    rfl

theorem base_affine (k : Nat) (small : k < n) :
    base k = affinePoint (k • generator) := by
  have lt : k < 2^521 := lt_trans small (by decide)
  cases eq : k • generator with
  | zero => exact base_infinity k lt eq
  | some x y h => exact base_correct k lt x y h eq

theorem difference (s e : Nat) (q : curve.Point) (hs : s < n) (he : e < n) :
    plus [base s,times (n-e) (affinePoint q)] =
      affinePoint (s • generator - e • q) := by
  have neg : (n-e) • q = -(e • q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul,Nat.sub_add_cancel he.le]
    exact all_killed q
  rw [base_affine _ hs,times_correct,neg,sub_eq_add_neg]
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    using plus_correct [s • generator,-(e • q)]

theorem split_sig (r s : Bytes) (hr : r.size = 66) (hs : s.size = 66) :
    (r ++ s).size = 132 ∧ (r ++ s).extract 0 66 = r ∧ (r ++ s).extract 66 132 = s := by
  refine ⟨by simp [hr,hs],?_,?_⟩
  · rw [← hr,Array.extract_append_left]
    simp
  · rw [show 132 = r.size+s.size by omega,← hr,Array.extract_append_right]
    simp

theorem equation_some (sp : Profile) (pk m r s : Bytes)
    (hr : r.size = 66) (hs : s.size = 66) (key nonce : J)
    (a : unpack pk = some key) (b : unpack r = some nonce) (small : num s < n) :
    equation sp pk m (r ++ s) =
      some ⟨key,nonce,num s,hash sp "schnorr/challenge" [r,pk,m]⟩ := by
  obtain ⟨size,left,right⟩ := split_sig r s hr hs
  simp only [equation,size,left,right,a,b,small,guard_true,pure_bind]
  rfl

private theorem equation_inputs (sp : Profile) (pk m r s : Bytes)
    (hr : r.size = 66) (hs : s.size = 66) (t : Equation)
    (ok : equation sp pk m (r ++ s) = some t) :
    (∃ key, unpack pk = some key) ∧ (∃ nonce, unpack r = some nonce) ∧ num s < n := by
  obtain ⟨size,left,right⟩ := split_sig r s hr hs
  simp only [equation,size,left,right,guard_true,pure_bind] at ok
  cases a : unpack pk with
  | none => rw [a] at ok; contradiction
  | some key =>
    cases b : unpack r with
    | none => rw [a,b] at ok; contradiction
    | some nonce =>
      refine ⟨⟨_,rfl⟩,⟨_,rfl⟩,?_⟩
      by_contra bad
      simp only [a,b,guard,bad,ite_false] at ok
      contradiction

theorem packed_lift (bs : Bytes) (width : bs.size = 66)
    (point : ∃ q, Batch.packedPoint bs q) : ∃ a, unpack bs = some a := by
  obtain ⟨_,x,y,h,_,hx,hy⟩ := point
  rw [← Batch.packed_bytes width hx hy]
  exact ⟨_,unpack_pack x y h⟩

theorem packed_of_unpack (bs : Bytes) (a : J) (ok : unpack bs = some a) :
    ∃ q, Batch.packedPoint bs q := by
  obtain ⟨wire,x,y,h,rfl⟩ := unpack_sound _ _ ok
  rw [← wire]
  exact ⟨.some x y h,x,y,h,rfl,(Triple.packed_parts x y).1,(Triple.packed_parts x y).2.symm⟩

-- The draft compares the x coordinate and parity of sG-eP. Together
-- they identify the decoded nonce, including its original sign.
private theorem prepared_iff (sp : Profile) (pk m r s : Bytes)
    (hr : r.size = 66) (hs : s.size = 66) (key nonce : J)
    (a : unpack pk = some key) (b : unpack r = some nonce) (small : num s < n) :
    verify sp pk m (r ++ s) = true ↔ Triple.accepts sp pk m r s := by
  have prep := equation_some sp pk m r s hr hs key nonce a b small
  obtain ⟨keyBytes,x,y,h,rfl⟩ := unpack_sound _ _ a
  obtain ⟨nonceBytes,u,v,j,rfl⟩ := unpack_sound _ _ b
  let q : curve.Point := .some x y h
  let t : curve.Point := .some u v j
  let e := hash sp "schnorr/challenge" [r,pk,m]
  let z := num s • generator - e • q
  have k : Batch.packedPoint pk q := by
    rw [← keyBytes]
    exact ⟨x,y,h,rfl,(Triple.packed_parts x y).1,(Triple.packed_parts x y).2.symm⟩
  have nenc : Batch.packedPoint r t := by
    rw [← nonceBytes]
    exact ⟨u,v,j,rfl,(Triple.packed_parts u v).1,(Triple.packed_parts u v).2.symm⟩
  rw [Batch.row_iff sp pk m r s hr ⟨q,t,num s,e,1⟩ k nenc rfl small rfl,
    Batch.valid,← sub_eq_iff_eq_add,verify,prep]
  let diff := plus [base (num s),times (n-e) (affinePoint q)]
  change (diff.z != 0 && diff.y%2 == v.val%2 && diff.x == u.val) = true ↔ z = t
  have eq : diff = affinePoint z := difference _ _ _ small (Nat.mod_lt _ prime_n.pos)
  rw [eq]
  cases z with
  | zero => simp [affinePoint,t]
  | some c d g =>
    simp only [affinePoint,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨⟨_,parity⟩,same⟩
      apply Batch.packed_unique _ nenc
      rw [← nonceBytes]
      exact ⟨c,d,g,rfl,(Triple.packed_parts u v).1.trans same.symm,
        parity.trans (Triple.packed_parts u v).2.symm⟩
    · intro same
      unfold t at same
      cases same
      simp

-- Failed preparation cannot reject a signature accepted by the
-- projective verification predicate. Acceptance supplies witnesses for both
-- packed points as well as the scalar bound.
theorem verify_iff (sp : Profile) (pk m r s : Bytes)
    (width : pk.size = 66) (hr : r.size = 66) (hs : s.size = 66) :
    verify sp pk m (r ++ s) = true ↔ Triple.accepts sp pk m r s := by
  constructor
  · intro pass
    cases ok : equation sp pk m (r ++ s) with
    | none => rw [verify,ok] at pass; contradiction
    | some t =>
      obtain ⟨⟨key,a⟩,⟨nonce,b⟩,small⟩ := equation_inputs sp pk m r s hr hs t ok
      exact (prepared_iff sp pk m r s hr hs key nonce a b small).mp pass
  · intro pass
    obtain ⟨small,key,nonce⟩ := Batch.acceptance_requires_points _ _ _ _ _ pass
    obtain ⟨k,a⟩ := packed_lift _ width key
    obtain ⟨q,b⟩ := packed_lift _ hr nonce
    exact (prepared_iff sp pk m r s hr hs k q a b small).mpr pass

-- Compare the checked draft directly with the byte result of the
-- signing trace, including the invalid secret and zero nonce exits.
theorem checked_exact (sp : Profile) (sk m aux : Bytes)
    (width : sk.size = 66) (size : aux.size = 32) :
    signChecked sp sk m aux = Triple.signingSpec sp (num sk) m aux := by
  unfold signChecked publicX Triple.signingSpec
  by_cases good : num sk < n ∧ num sk ≠ 0
  case neg =>
    have bad : ¬ (sk.size = 66 ∧ 0 < num sk ∧ num sk < n) := by omega
    simp only [guard,bad,good,ite_false]
    rfl
  have valid : 0 < num sk := Nat.pos_of_ne_zero good.2
  simp only [width,valid,good.1,size,true_and,guard_true,pure_bind,ite_eq_left good.2]
  let pk := pack (base (num sk))
  let k := Triple.signNonce sp (num sk) pk m aux
  change (do
    guard (k ≠ 0)
    guard (verify sp pk m (schnorr sp (num sk) m aux))
    return schnorr sp (num sk) m aux) =
      if k = 0 then none else some (schnorr sp (num sk) m aux)
  by_cases zero : k = 0
  · simp only [guard,ne_eq,zero,not_true_eq_false,ite_false,ite_true]
    rfl
  obtain ⟨r,s,hr,hs,wire,pass⟩ := oracle_signature sp (num sk) m aux good.1 good.2 zero
  have test := (verify_iff sp pk m r s (by simp [pk,pack,be]) hr hs).mpr pass
  rw [wire,test,ite_eq_right zero]
  simp only [zero,ne_eq,not_false_eq_true,guard_true,pure_bind]
  rfl

theorem trace_checked (sp : Profile) (sk m aux : Bytes) (out : Option Bytes)
    (width : sk.size = 66) (size : aux.size = 32)
    (trace : Triple.signTrace sp (num sk) m aux out) :
    out = signChecked sp sk m aux := by
  rw [checked_exact sp sk m aux width size]
  exact Triple.signTrace_exact _ _ _ _ _ trace

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.base_affine, ``P521.Spec.verify_iff, ``P521.Spec.checked_exact,
      ``P521.Spec.trace_checked] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
