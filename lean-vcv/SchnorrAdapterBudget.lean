import SchnorrOverlapForgery
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-! Query budget for the public-key-only transcript adapter. -/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec
open SchnorrRoute

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

noncomputable section

def charge {tail : Nat} (sign : Bool) : (Wire tail).Domain → Bool
  | .inl (.inl _) => false
  | .inl (.inr _) => !sign
  | .inr _ => sign

def typedCharge (sign : Bool) (q : TypedWorld.Domain) : Bool :=
  if sign then (q matches .inr _) else (q matches .inl (.inr _))

private theorem local_coins {α : Type} (p : ProbComp α) (sign : Bool) :
    (liftComp p TypedWorld).IsQueryBoundP (fun q => typedCharge sign q = true) 0 := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind i k ih =>
    rw [liftComp_bind,liftComp_query]
    change IsQueryBoundP (liftM (TypedWorld.query (.inl (.inl i))) >>=
      fun u => liftComp (k u) TypedWorld) (fun t => typedCharge sign t = true) 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨by simp [typedCharge], fun u => by simpa [typedCharge] using ih u⟩

private theorem raw_limit (id : String) (pk : SchnorrCurve.PackedPoint) (tail : Nat)
    (x : Bytes) (sign : Bool) :
    (rawDraw id pk tail x).IsQueryBoundP (fun q => typedCharge sign q = true)
      (if sign then 0 else 1) := by
  unfold rawDraw
  refine isQueryBoundP_bind_le (n := (if sign then 0 else 1)) (m := 0) ?_ (fun u _ => ?_) (Nat.add_zero _).le
  · unfold drawPrefix
    cases h : route id pk x with
    | none => exact (local_coins _ sign).mono (Nat.zero_le _)
    | some t =>
      cases t with
      | inl a => exact (local_coins _ sign).mono (Nat.zero_le _)
      | inr z =>
        change (liftM (TypedWorld.query (.inl (.inr (z.1.val,z.2)))) >>=
          fun c : SchnorrCurve.Scalar => liftComp (Security.liftChallenge c) TypedWorld)
            |>.IsQueryBoundP (fun q => typedCharge sign q = true) (if sign then 0 else 1)
        rw [isQueryBoundP_query_bind_iff]
        constructor
        · cases sign <;> simp [typedCharge]
        · intro c
          cases sign
          · change (liftComp (Security.liftChallenge c) TypedWorld).IsQueryBoundP
              (fun t => typedCharge false t = true) 0
            generalize Security.liftChallenge c = p
            exact local_coins p false
          · change (liftComp (Security.liftChallenge c) TypedWorld).IsQueryBoundP
              (fun t => typedCharge true t = true) 0
            generalize Security.liftChallenge c = p
            exact local_coins p true
  · rw [isQueryBoundP_map_iff]
    exact local_coins _ sign
private theorem raw_aux_free (id : String) (pk : SchnorrCurve.PackedPoint) (tail : Nat)
    (a : Aux) (s : State tail) (sign : Bool) :
    ((readAux id pk tail a).run s).IsQueryBoundP (fun q => typedCharge sign q = true) 0 := by
  rw [readAux, StateT.run_map, isQueryBoundP_map_iff]
  cases h : s.raw (encodeCell id pk (.inl a)) with
  | some z => rw [fillRaw_hit _ _ _ _ _ _ h]; simp
  | none =>
    simp only [fillRaw, StateT.run, h, rawDraw_aux, bind_assoc]
    refine isQueryBoundP_bind_zero _ _ (local_coins _ sign) fun _ =>
      isQueryBoundP_bind_zero _ _ (local_coins _ sign) (fun _ => isQueryBoundP_pure _ _ _)

private theorem runRaw_bound (id : String) (pk : SchnorrCurve.PackedPoint) (tail : Nat)
    (ask : WireProbe tail) (s : State tail) (sign : Bool) :
    ((runRaw id pk tail ask).run s).IsQueryBoundP (fun q => typedCharge sign q = true)
      (if sign then 0 else 1) := by
  simp only [runRaw, StateT.run, fillRaw]
  cases h : s.raw ask.1 with
  | some y => simp
  | none =>
    simp only [bind_assoc,pure_bind]
    exact isQueryBoundP_bind_le (m := 0) (raw_limit id pk tail ask.1 sign)
      (fun _ _ => isQueryBoundP_pure _ _ _) (by omega)

private theorem runSign_bound (id : String) (pk : SchnorrCurve.PackedPoint) (tail : Nat)
    (ask : WireSign) (s : State tail) (sign : Bool) :
    ((runSign id pk tail ask).run s).IsQueryBoundP (fun q => typedCharge sign q = true)
      (if sign then 1 else 0) := by
  simp only [runSign, StateT.run]
  refine isQueryBoundP_bind_le (m := (if sign then 1 else 0)) (raw_aux_free id pk tail _ s sign) (fun z _ => ?_) (by omega)
  cases h : z.2.signed (z.1,pk.val,ask.2) with
  | some answer => simp
  | none =>
    refine isQueryBoundP_bind_le (n := (if sign then 1 else 0)) (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _) (by omega)
    cases sign <;> simp [typedSign, typedCharge]

private theorem step_bound (id : String) (pk : SchnorrCurve.PackedPoint) (tail : Nat)
    (sign : Bool) (t : (Wire tail).Domain) (s : State tail) :
    (((impl id pk tail) t).run s).IsQueryBoundP (fun q => typedCharge sign q = true)
      (if charge sign t then 1 else 0) := by
  rcases t with ((i | a) | b)
  · cases sign <;> simp [impl,charge,typedCharge]
  · cases sign <;> exact runRaw_bound id pk tail a s _
  · exact runSign_bound id pk tail b s sign

private theorem budget_transport {ι α : Type} {spec : OracleSpec ι} (x : OracleComp spec α)
    (p q : spec.Domain → Prop) [dp : DecidablePred p] [dq : DecidablePred q]
    (eq : p = q) (n : ℕ) (h : x.IsQueryBoundP p n) : x.IsQueryBoundP q n := by
  subst q
  have same : dp = dq := Subsingleton.elim _ _
  cases same
  exact h

theorem adapter_budget (id : String) (tail : Nat) (a : WireAdversary tail)
    (qS qH : ℕ)
    (hS : ∀ pk, (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : ∀ pk, (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    ∀ pk, FiatShamir.signHashQueryBound (M := Bytes) (Commit := Option SchnorrCurve.PackedPoint)
      (Chal := SchnorrCurve.Scalar) (S' := TypedSig)
      (oa := (adversary id tail a).main pk) qS qH := by
  intro pk
  unfold adversary
  simp only [FiatShamir.signHashQueryBound]
  split
  · exact ⟨trivial,trivial⟩
  rename_i key _
  have carry (sign : Bool) (q : ℕ)
      (h : (a key).IsQueryBoundP (fun t => charge sign t = true) q) :
      (do
        let res ← (simulateQ (impl id key tail) (a key)).run (State.empty tail)
        return (res.1.1.val,(unpack res.1.2).getD (none,0)) : OracleComp TypedWorld _)
          |>.IsQueryBoundP (fun t => typedCharge sign t = true) q := by
    have hb := h.simulateQ_run_of_step_le (cost := 1) (q := fun t => typedCharge sign t = true)
      (fun t ht s => by simpa only [ht,ite_true] using step_bound id key tail sign t s)
      (fun t ht s => by simpa only [Bool.eq_false_iff.mpr ht, Bool.false_eq_true, ite_false]
        using step_bound id key tail sign t s)
      (State.empty tail)
    exact isQueryBoundP_bind_le hb (m := 0) (fun _ _ => isQueryBoundP_pure _ _ _) (by omega)
  constructor
  · have pred : typedCharge true = fun t => (t matches .inr _) := by
      funext t
      rcases t with ((i | a) | b) <;> rfl
    apply budget_transport _ (fun t => typedCharge true t = true) _ _ _ (carry true qS (hS key))
    rw [pred]
    funext t
    rcases t with ((i | a) | b) <;> rfl
  · have pred : typedCharge false = fun t => (t matches .inl (.inr _)) := by
      funext t
      rcases t with ((i | a) | b) <;> rfl
    apply budget_transport _ (fun t => typedCharge false t = true) _ _ _ (carry false qH (hH key))
    rw [pred]
    funext t
    rcases t with ((i | a) | b) <;> rfl

private theorem fill_raw_bound (id : String) (pk : SchnorrCurve.PackedPoint)
    (tail : Nat) (x : Bytes) (s : State tail) (sign : Bool) :
    ((fillRaw id pk tail x).run s).IsQueryBoundP (fun q => typedCharge sign q = true)
      (if sign then 0 else 1) := by
  unfold fillRaw StateT.run
  cases h : s.raw x with
  | some y => simp
  | none =>
    exact isQueryBoundP_bind_le (m := 0) (raw_limit id pk tail x sign)
      (fun _ _ => isQueryBoundP_pure _ _ _) (Nat.add_zero _).le

private theorem eager_sign_bound (id : String) (pk : SchnorrCurve.PackedPoint)
    (tail : Nat) (ask : WireSign) (s : State tail) (sign : Bool) :
    ((runSignEager id pk tail ask).run s).IsQueryBoundP (fun q => typedCharge sign q = true) 1 := by
  simp only [runSignEager,StateT.run]
  refine isQueryBoundP_bind_le (m := 1) (raw_aux_free id pk tail _ s sign)
    (fun z _ => ?_) (Nat.zero_add _).le
  cases h : z.2.signed (z.1,pk.val,ask.2) with
  | some signature => simp
  | none =>
    have first : (typedSign ask.2.val).IsQueryBoundP (fun q => typedCharge sign q = true)
        (if sign then 1 else 0) := by cases sign <;> simp [typedSign,typedCharge]
    refine isQueryBoundP_bind_le (m := (if sign then 0 else 1)) first (fun r _ => ?_) ?_
    · refine isQueryBoundP_bind_le (m := 0) (fill_raw_bound id pk tail _ _ sign)
        (fun _ _ => isQueryBoundP_pure _ _ _) (Nat.add_zero _).le
    · cases sign <;> decide

private def eagerCharge {tail : Nat} (sign : Bool) (t : (Wire tail).Domain) : Prop :=
  charge true t = true ∨ (sign = false ∧ charge false t = true)

private instance {tail : Nat} (sign : Bool) : DecidablePred (eagerCharge (tail := tail) sign) :=
  fun t => inferInstanceAs (Decidable (charge true t = true ∨ (sign = false ∧ charge false t = true)))

private theorem eager_step_bound (id : String) (pk : SchnorrCurve.PackedPoint) (tail : Nat)
    (sign : Bool) (t : (Wire tail).Domain) (s : State tail) :
    (((eagerImpl id pk tail) t).run s).IsQueryBoundP (fun q => typedCharge sign q = true)
      (if eagerCharge sign t then 1 else 0) := by
  rcases t with ((n | raw) | ask)
  · cases sign <;> simp [eagerImpl,impl,eagerCharge,charge,typedCharge]
  · cases sign
    · exact runRaw_bound id pk tail raw s false
    · exact runRaw_bound id pk tail raw s true
  · exact eager_sign_bound id pk tail ask s sign

theorem augmented_budget (id : String) (tail : Nat) (a : WireAdversary tail)
    (qS qH : ℕ)
    (hS : ∀ pk, (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : ∀ pk, (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    ∀ pk, FiatShamir.signHashQueryBound (M := Bytes) (Commit := Option SchnorrCurve.PackedPoint)
      (Chal := SchnorrCurve.Scalar) (S' := TypedSig)
      (oa := (augmentedAdversary id tail a).main pk) qS (qH + qS + 1) := by
  intro pk
  unfold augmentedAdversary
  simp only [FiatShamir.signHashQueryBound]
  split
  · exact ⟨trivial,trivial⟩
  rename_i key _
  have carry (sg : Bool) (q : ℕ)
      (h : (a key).IsQueryBoundP (eagerCharge sg) q) :
      ((simulateQ (eagerImpl id key tail) (a key)).run (State.empty tail)).IsQueryBoundP (fun t => typedCharge sg t = true) q := by
    have hb := h.simulateQ_run_of_step_le (cost := 1) (q := fun t => typedCharge sg t = true)
      (fun t ht s => by simpa only [ht,ite_true] using eager_step_bound id key tail sg t s)
      (fun t ht s => by simpa only [ht,ite_false] using eager_step_bound id key tail sg t s)
      (State.empty tail)
    simpa only [Nat.mul_one] using hb
  have inputS : (a key).IsQueryBoundP (eagerCharge true) qS := by
    apply budget_transport _ _ _ _ _ (hS key)
    funext t; simp [eagerCharge]
  have inputH : (a key).IsQueryBoundP (eagerCharge false) (qH + qS) := by
    rw [Nat.add_comm]
    have hb := (hS key).or (hH key)
    -- The two wire and signing predicates are disjoint.
    apply budget_transport _ _ _ _ _ hb
    funext t; simp [eagerCharge]
  constructor
  · have dest := isQueryBoundP_bind_le (carry true qS inputS) (m := 0)
      (fun z _ => show (match maskWitness id pk z.2.auxLog z.2.rawLog with
        | some x => witnessForge x (z.2.seen.map Subtype.val)
        | none => pure (z.1.1.val,(unpack z.1.2).getD (none,0))).IsQueryBoundP
          (fun t => typedCharge true t = true) 0 by
        split
        · rename_i x h
          simp [witnessForge,typedHash,typedCharge]
        · exact isQueryBoundP_pure _ _ _)
      (Nat.add_zero _).le
    apply budget_transport _ (fun t => typedCharge true t = true) _ _ _ dest
    funext t; rcases t with ((i | a) | b) <;> rfl
  · have dest := isQueryBoundP_bind_le (carry false (qH+qS) inputH) (m := 1)
      (fun z _ => show (match maskWitness id pk z.2.auxLog z.2.rawLog with
        | some x => witnessForge x (z.2.seen.map Subtype.val)
        | none => pure (z.1.1.val,(unpack z.1.2).getD (none,0))).IsQueryBoundP
          (fun t => typedCharge false t = true) 1 by
        split
        · rename_i x h
          simp [witnessForge,typedHash,typedCharge]
        · exact isQueryBoundP_pure _ _ _) (le_refl _)
    apply budget_transport _ (fun t => typedCharge false t = true) _ _ _ dest
    funext t; rcases t with ((i | a) | b) <;> rfl

end
end P521.Spec.SchnorrAdapter
