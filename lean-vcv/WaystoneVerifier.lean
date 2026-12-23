import WaystoneConcrete
import TweakedSchnorr

/-! The final verifier in the additive-tweak game. Only the verification
    step crosses the wire here. The signer still uses fresh randomness
    and the shared challenge oracle is still indexed by typed triples. -/
namespace P521.Waystone

open Spec Spec.SchnorrCurve Spec.SchnorrCurve.Short256 Spec.Tweaked
open OracleComp OracleSpec
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

local instance : DecidableEq Point := Classical.decEq _

-- This is the payload after the fixed challenge tag. There is no length
-- prefix on m. The first two fields occupy exactly 66 bytes each.
def payload (R Q : Point) (m : Bytes) :=
  Waystone.point (affinePoint R) ++ Waystone.point (affinePoint Q) ++ m

theorem payload_injective (R Q R' Q' : Point) (m m' : Bytes)
    (hr : R ≠ 0) (hq : Q ≠ 0) (hr' : R' ≠ 0) (hq' : Q' ≠ 0)
    (h : payload R Q m = payload R' Q' m') :
    R = R' ∧ Q = Q' ∧ m = m' := by
  have unique (P P' : Point) (hp : P ≠ 0) (hp' : P' ≠ 0)
      (eq : Waystone.point (affinePoint P) = Waystone.point (affinePoint P')) :
      P = P' := by
    have read := congrArg readPoint eq
    rw [read_affine _ hp, read_affine _ hp'] at read
    exact affine_injective (Option.some.inj read)
  unfold payload at h
  obtain ⟨keys,msg⟩ := Array.append_inj h (by simp [Waystone.point,be])
  obtain ⟨r,q⟩ := Array.append_inj keys (by simp [Waystone.point,be])
  exact ⟨unique _ _ hr hr' r,unique _ _ hq hq' q,msg⟩

-- The inverse is used only in the proof model. A successful read is
-- always in the image of affinePoint by finite_of_read.
private def recover : J → Point := Function.invFun affinePoint

private theorem recover_affine (P : Point) : recover (affinePoint P) = P :=
  Function.leftInverse_invFun affine_injective P

def ask (r p : J) (m : Bytes) : OracleComp Ambient Nat := do
  let e ← challengeAt (recover p,m) (encode (recover r))
  return e.val

def checkBytes := verifyM ask

theorem reject (pk m sig : Bytes) (bad : readPoint pk = none ∨ readSignature sig = none) :
    checkBytes pk m sig = pure false := by
  unfold checkBytes verifyM
  rcases bad with h | h
  · rw [h]
  · rw [h]; cases readPoint pk <;> rfl

theorem equation_eq (Q R : Point) (s : Scalar) (e : E) :
    Waystone.equation (affinePoint Q) (affinePoint R) s.val e.val =
      proto.verify Q (encode R) e s := by
  change _ = decide (s • generator = SchnorrCurve.lift (encode R) + embed e • Q)
  rw [Bool.eq_iff_iff,decide_eq_true_iff, lift_encode,embed,nat_action,scalar_action s]
  exact equation_iff _ _ Q R _ _ rfl rfl s.val_lt

private theorem parsed {M : Type → Type} [Monad M] (f : J → J → Bytes → M Nat)
    (pk m sig : Bytes) (p r : J) (s : Nat)
    (hp : readPoint pk = some p) (hs : readSignature sig = some (r,s)) :
    verifyM f pk m sig = (f r p m >>= fun e => pure (Waystone.equation p r s e)) := by
  unfold verifyM
  rw [hp,hs]

private theorem use_answer (get : OracleComp Ambient E) (f : Nat → Bool) (g : E → Bool)
    (h : ∀ e : E, f e.val = g e) :
    ((get >>= fun e => pure e.val) >>= fun t => pure (f t)) =
      (get >>= fun e => pure (g e)) := by
  simp only [bind_assoc,pure_bind,h]

-- The query as well as the decision must match. This equality holds
-- before choosing an interpreter, including when a previous call has
-- already populated the hash cache.
theorem check_eq (Q R : Point) (m : Bytes) (s : Scalar) (hq : Q ≠ 0) (hr : R ≠ 0) :
    checkBytes (Waystone.point (affinePoint Q)) m
      (compact (Waystone.point (affinePoint R) ++ be 66 s.val)) =
    (do
      let e ← challengeAt (Q,m) (encode R)
      return proto.verify Q (encode R) e s) := by
  refine (parsed ask _ _ _ _ _ _ (read_affine Q hq)
    (read_signature _ _ (read_affine R hr) s.val_lt)).trans ?_
  unfold ask
  rw [recover_affine,recover_affine]
  exact use_answer _ _ _ (equation_eq Q R s)

-- In the deterministic instantiation the typed verifier gets the
-- actual big-endian digest. There is no reduction or truncation.
def digestChallenge (R Q : Point) (m : Bytes) : E :=
  ⟨num (tagged "challenge" (payload R Q m)),challenge_lt _ _ _⟩

theorem concrete_eq (Q R : Point) (m : Bytes) (s : Scalar) (hq : Q ≠ 0) (hr : R ≠ 0) :
    verify (Waystone.point (affinePoint Q)) m
      (compact (Waystone.point (affinePoint R) ++ be 66 s.val)) =
    proto.verify Q (encode R) (digestChallenge R Q m) s := by
  unfold verify
  rw [verifyWith_eq,read_affine _ hq,read_signature _ _ (read_affine _ hr) s.val_lt]
  exact equation_eq Q R s (digestChallenge R Q m)

-- Classify arbitrary wire submissions, including malformed ones. The
-- deterministic and oracle instantiations agree on the decoded tuple.
theorem check_cases (pk m sig : Bytes) :
    (checkBytes pk m sig = pure false ∧ verify pk m sig = false) ∨
    ∃ (Q R : Point) (s : Scalar), Q ≠ 0 ∧ R ≠ 0 ∧
      Waystone.point (affinePoint Q) = pk ∧
      compact (Waystone.point (affinePoint R) ++ be 66 s.val) = sig ∧
      verify pk m sig = proto.verify Q (encode R) (digestChallenge R Q m) s ∧
      checkBytes pk m sig = (do
        let e ← challengeAt (Q,m) (encode R)
        return proto.verify Q (encode R) e s) := by
  cases hp : readPoint pk with
  | none => exact .inl ⟨reject _ _ _ (.inl hp),by rw [verify,verifyWith_eq,hp]⟩
  | some p =>
    cases hs : readSignature sig with
    | none => exact .inl ⟨reject _ _ _ (.inr hs),by rw [verify,verifyWith_eq,hp,hs]⟩
    | some rs =>
      obtain ⟨r,s⟩ := rs
      obtain ⟨Q,hq,rfl,rfl⟩ := finite_of_read _ _ hp
      obtain ⟨lt,hr,rfl⟩ := signature_canonical _ _ _ hs
      obtain ⟨R,hR,rfl,_⟩ := finite_of_read _ _ hr
      have val : (s : Scalar).val = s := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt]
      refine .inr ⟨Q,R,s,hq,hR,rfl,by rw [val],?_,?_⟩
      · simpa only [val] using concrete_eq Q R m s hq hR
      · simpa only [val] using check_eq Q R m s hq hR

-- For arbitrary bytes, identify the exact typed inputs and the query
-- the game makes. The deterministic check uses the digest, while the
-- game receives its challenge from the ambient oracle.
theorem accepts_iff_typed (pk m sig : Bytes) :
    Refinement.accepts SHA256.digest pk m sig ↔
    ∃ (Q R : Point) (s : Scalar), Q ≠ 0 ∧ R ≠ 0 ∧
      Waystone.point (affinePoint Q) = pk ∧
      compact (Waystone.point (affinePoint R) ++ be 66 s.val) = sig ∧
      proto.verify Q (encode R) (digestChallenge R Q m) s = true ∧
      checkBytes pk m sig = (do
        let e ← challengeAt (Q,m) (encode R)
        return proto.verify Q (encode R) e s) := by
  rw [← Refinement.verify_iff_imported]
  constructor
  · intro ok
    rcases check_cases pk m sig with bad | ⟨Q,R,s,hq,hr,hpk,hsig,det,query⟩
    · rw [bad.2] at ok
      contradiction
    · exact ⟨Q,R,s,hq,hr,hpk,hsig,det.symm.trans ok,query⟩
  · rintro ⟨Q,R,s,hq,hr,rfl,rfl,ok,_⟩
    rwa [concrete_eq Q R m s hq hr]

-- Interpret the same rule we export to Rocq at the last step of the
-- game. The concrete digest supplies the deterministic challenge only.
theorem decision_iff_typed (pk m sig : Bytes) :
    Refinement.decision (ByteLists.unpack pk) (ByteLists.unpack m) (ByteLists.unpack sig) ↔
    ∃ (Q R : Point) (s : Scalar), Q ≠ 0 ∧ R ≠ 0 ∧
      Waystone.point (affinePoint Q) = pk ∧
      compact (Waystone.point (affinePoint R) ++ be 66 s.val) = sig ∧
      proto.verify Q (encode R) (digestChallenge R Q m) s = true ∧
      checkBytes pk m sig = (do
        let e ← challengeAt (Q,m) (encode R)
        return proto.verify Q (encode R) e s) := by
  rw [← Refinement.verify_iff_decision,Refinement.verify_iff_imported,accepts_iff_typed]

-- The exported predicate fixes the operations used to interpret the
-- rule. The oracle query below is the one made by the typed game.
theorem concrete_iff_typed (pk m sig : Bytes) :
    Refinement.concrete (ByteLists.unpack pk) (ByteLists.unpack m) (ByteLists.unpack sig) ↔
    ∃ (Q R : Point) (s : Scalar), Q ≠ 0 ∧ R ≠ 0 ∧
      Waystone.point (affinePoint Q) = pk ∧
      compact (Waystone.point (affinePoint R) ++ be 66 s.val) = sig ∧
      proto.verify Q (encode R) (digestChallenge R Q m) s = true ∧
      checkBytes pk m sig = (do
        let e ← challengeAt (Q,m) (encode R)
        return proto.verify Q (encode R) e s) := by
  rw [Refinement.concrete_eq,decision_iff_typed]

-- The typed game stores a commitment in its own codec. Recover its
-- mathematical point before applying the Waystone header.
def wireTrial (d : Scalar) (A : Adversary) : OracleComp Ambient Bool := do
  let ((a,r,s),seen) ← (simulateQ (native (d • generator) d) (A (d • generator))).run
  let m := address a
  let ok ← checkBytes (Waystone.point (affinePoint m.1)) m.2
    (compact (Waystone.point (affinePoint (SchnorrCurve.lift (some r))) ++ be 66 s.val))
  return !decide (m ∈ seen) && ok

theorem wire_trial_eq (d : Scalar) (A : Adversary) :
    wireTrial d A = trial d A := by
  unfold wireTrial trial
  apply bind_congr
  rintro ⟨⟨a,r,s⟩,seen⟩
  have hp : (address a).1 ≠ 0 := a.1.property
  have hr : SchnorrCurve.lift (some r) ≠ 0 := by
    intro h
    have eq := encode_lift (some r)
    rw [h] at eq
    contradiction
  dsimp only
  rw [check_eq _ _ _ _ hp hr,encode_lift,bind_assoc]
  simp only [pure_bind]

local instance : Nonempty Key := ⟨⟨1,one_ne_zero⟩⟩
local instance : SampleableType Key := SampleableType.ofFintype _

def wireAdvantage (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← (($ᵗ Key) >>= fun d =>
    (simulateQ Hash.romImpl (wireTrial d.val A)).run' ∅)}[win = true]

theorem wire_advantage_eq (A : Adversary) : wireAdvantage A = keyAdvantage A := by
  unfold wireAdvantage keyAdvantage
  simp only [wire_trial_eq]

end
end P521.Waystone
