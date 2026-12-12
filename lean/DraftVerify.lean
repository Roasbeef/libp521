import DraftLift
import SignExact

namespace P521.Spec
open WeierstrassCurve.Affine

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem base_affine (k : Nat) (small : k < n) :
    base k = affinePoint (k • generator) := by
  have lt : k < 2^521 := lt_trans small (by decide)
  cases eq : k • generator with
  | zero => exact base_infinity k lt eq
  | some x y h => exact base_correct k lt x y h eq

private theorem difference (s e : Nat) (q : curve.Point) (hs : s < n) (he : e < n) :
    plus [base s,times (n-e) (affinePoint q)] =
      affinePoint (s • generator - e • q) := by
  have neg : (n-e) • q = -(e • q) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_smul,Nat.sub_add_cancel he.le]
    exact all_killed q
  rw [base_affine _ hs,times_correct,neg,sub_eq_add_neg]
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    using plus_correct [s • generator,-(e • q)]

private theorem split_sig (r s : Bytes) (hr : r.size = 66) (hs : s.size = 66) :
    (r ++ s).size = 132 ∧ (r ++ s).extract 0 66 = r ∧ (r ++ s).extract 66 132 = s := by
  refine ⟨by simp [hr,hs],?_,?_⟩
  · rw [← hr,Array.extract_append_left]
    simp
  · rw [show 132 = r.size+s.size by omega,← hr,Array.extract_append_right]
    simp

private theorem equation_some (sp : Profile) (pk m r s : Bytes)
    (hr : r.size = 66) (hs : s.size = 66) (key nonce : J)
    (a : liftX pk 0 = some key) (b : liftX r 0 = some nonce) (small : num s < n) :
    equation sp pk m (r ++ s) =
      some ⟨key,nonce,num s,hash sp "schnorr/challenge" [r,pk,m]⟩ := by
  obtain ⟨size,left,right⟩ := split_sig r s hr hs
  simp only [equation,size,left,right,a,b,small,guard_true,pure_bind]
  rfl

private theorem equation_inputs (sp : Profile) (pk m r s : Bytes)
    (hr : r.size = 66) (hs : s.size = 66) (t : Equation)
    (ok : equation sp pk m (r ++ s) = some t) :
    (∃ key, liftX pk 0 = some key) ∧ (∃ nonce, liftX r 0 = some nonce) ∧ num s < n := by
  obtain ⟨size,left,right⟩ := split_sig r s hr hs
  simp only [equation,size,left,right,guard_true,pure_bind] at ok
  cases a : liftX pk 0 with
  | none => rw [a] at ok; contradiction
  | some key =>
    cases b : liftX r 0 with
    | none => rw [a,b] at ok; contradiction
    | some nonce =>
      refine ⟨⟨_,rfl⟩,⟨_,rfl⟩,?_⟩
      by_contra bad
      simp only [a,b,guard,bad,ite_false] at ok
      contradiction

-- After both lifts, the last test checks the affine result of sG-eP.
-- A finite result with the right parity has a unique x encoding.
private theorem prepared_iff (sp : Profile) (pk m r s : Bytes)
    (hr : r.size = 66) (hs : s.size = 66) (key nonce : J)
    (a : liftX pk 0 = some key) (b : liftX r 0 = some nonce) (small : num s < n) :
    verify sp pk m (r ++ s) = true ↔ Triple.accepts sp pk m r s := by
  have prep := equation_some sp pk m r s hr hs key nonce a b small
  obtain ⟨_,x,y,h,hx,hy,rfl⟩ := liftX_sound pk 0 key a
  obtain ⟨_,u,v,j,hu,_,rfl⟩ := liftX_sound r 0 nonce b
  let q : curve.Point := .some x y h
  let e := hash sp "schnorr/challenge" [r,pk,m]
  let z := num s • generator - e • q
  have diff := difference (num s) e q small (Nat.mod_lt _ prime_n.pos)
  have exactKey : ∀ (w : K) (g : curve.Nonsingular (num pk) w), w.val%2 = 0 →
      (Point.some _ _ g : curve.Point) = q := by
    intro w g parity
    have canon : num pk = ((num pk : Nat) : K).val := by rw [hx,ZMod.natCast_zmod_val]
    exact Batch.even_unique (bs := pk) ⟨_,w,g,rfl,canon,parity⟩ ⟨x,y,h,rfl,hx,hy⟩
  have final : verify sp pk m (r ++ s) = true ↔
      match z with
      | .zero => False
      | .some c d _ => d.val%2 = 0 ∧ be 66 c.val = r := by
    rw [verify,prep]
    let t := plus [base (num s),times (n-e) (affinePoint q)]
    change (t.z != 0 && t.y%2 == 0 && t.x == u.val) = true ↔ _
    unfold t
    rw [diff]
    change ((affinePoint z).z != 0 && (affinePoint z).y%2 == 0 &&
      (affinePoint z).x == u.val) = true ↔ _
    cases z with
    | zero => simp [affinePoint]
    | some c d h =>
      simp only [affinePoint,Bool.and_eq_true,beq_iff_eq]
      have enc : be 66 c.val = r ↔ c.val = u.val := by
        have lt : c.val < p := modulus_eq ▸ c.val_lt
        constructor
        · intro eq
          rw [← hu,← eq,Triple.num_be _ _ (lt_trans lt (by decide))]
        · intro eq
          rw [eq,← hu,← hr,Triple.be_num]
      simp [enc]
  have iff := Triple.accepts_correct sp pk m r s
  dsimp only at iff
  rw [final,iff]
  constructor
  · intro pass
    have fits (k : K) : k.val < p := modulus_eq ▸ k.val_lt
    have g : curve.Nonsingular (num pk) y := by rwa [hx,ZMod.natCast_zmod_val]
    refine ⟨by rw [hx]; exact fits x,by rw [hu]; exact fits u,small,y,g,hy,?_⟩
    rw [exactKey _ _ hy]
    exact pass
  · rintro ⟨_,_,_,w,g,even,pass⟩
    rw [exactKey w g even] at pass
    exact pass

private theorem even_lift (bs : Bytes) (width : bs.size = 66)
    (point : ∃ q, Batch.evenPoint bs q) : ∃ a, liftX bs 0 = some a := by
  obtain ⟨_,x,y,h,_,input,even⟩ := point
  have lift := liftX_recovers bs x y h width input
  rw [even] at lift
  exact ⟨_,lift⟩

-- Failed preparation cannot reject a signature accepted by the
-- projective verification predicate. Acceptance supplies witnesses for both
-- even lifts as well as the scalar bound.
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
    obtain ⟨k,a⟩ := even_lift _ width key
    obtain ⟨q,b⟩ := even_lift _ hr nonce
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
  let pk := be 66 (base (num sk)).x
  let a := signed (num sk) (base (num sk)).y
  let k := Triple.signNonce sp a pk m aux
  change (do
    guard (k ≠ 0)
    guard (verify sp pk m (schnorr sp (num sk) m aux))
    return schnorr sp (num sk) m aux) =
      if k = 0 then none else some (schnorr sp (num sk) m aux)
  by_cases zero : k = 0
  · simp only [guard,ne_eq,zero,not_true_eq_false,ite_false,ite_true]
    rfl
  obtain ⟨r,s,hr,hs,wire,pass⟩ := oracle_signature sp (num sk) m aux good.1 good.2 zero
  have test := (verify_iff sp pk m r s (by simp [pk,be]) hr hs).mpr pass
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
