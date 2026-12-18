import Compact
import SchnorrEnd

/-!
The compact wire game returns a 131-byte final signature. Both the public
hash oracle and the signer still hash the original packed nonce point.
-/
namespace P521.Spec.SchnorrAdapter.CompactWire

open SchnorrCurve.Short256 OracleComp OracleSpec SchnorrRoute SchnorrCurve
open Security TwoRoleOracle DiffieHellman
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {tail : Nat}

def reply (sig : Option Bytes) := sig.bind Compact.encode

-- The checked signer never loses a successful answer to a framing failure.
theorem sign_roundtrip (sp : Profile) (sk m aux : Bytes) :
    (reply (signChecked sp sk m aux)).bind Compact.decode = signChecked sp sk m aux := by
  cases ok : signChecked sp sk m aux with
  | none => rfl
  | some full =>
    unfold signChecked at ok
    obtain ⟨pk,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,check,out⟩ := Option.bind_eq_some_iff.mp ok
    have verified : verify sp pk m full = true := by
      rw [← Option.some.inj out]
      by_contra h
      simp [guard,h] at check
    obtain ⟨wire,_,back,_,_⟩ := Compact.complete sp pk m full verified
    change (Compact.encode full).bind Compact.decode = some full
    rw [(Compact.encode_decode back).1,Option.bind_some]
    exact back

-- One query in, one query out. The adversary can choose the next request
-- based on the compact reply. Failures remain failures.
def forward (tail : Nat) : QueryImpl (Wire tail) (OracleComp (Wire tail)) where
  toFun
  | .inl q => liftM ((Wire tail).query (.inl q))
  | .inr ask => reply <$> liftM ((Wire tail).query (.inr ask))

def expand (wire : Bytes) := (Compact.decode wire).getD #[]

def adapt (a : WireAdversary tail) : WireAdversary tail := fun pk =>
  (fun out => (out.1,expand out.2)) <$> simulateQ (forward tail) (a pk)

theorem budget (a : WireAdversary tail) (pk : PackedPoint) (sign : Bool) (q : ℕ)
    (bound : (a pk).IsQueryBoundP (fun t => charge sign t = true) q) :
    (adapt a pk).IsQueryBoundP (fun t => charge sign t = true) q := by
  rw [adapt,isQueryBoundP_map_iff]
  generalize a pk = p at *
  induction p using OracleComp.inductionOn generalizing q with
  | pure _ => simp
  | query_bind i k ih =>
    rw [isQueryBoundP_query_bind_iff] at bound
    rw [simulateQ_bind,simulateQ_spec_query]
    cases i with
    | inl t =>
      simp only [forward,QueryImpl.mk_apply]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨bound.1,fun u => ih u _ (bound.2 u)⟩
    | inr t =>
      simp only [forward,QueryImpl.mk_apply,bind_map_left]
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨bound.1,fun u => ih (reply u) _ (bound.2 (reply u))⟩

def handle (id : String) (tail : Nat) (d : Scalar) (pk : PackedPoint) :
    QueryImpl (Wire tail) (StateT (State tail) (OracleComp (Frontend tail))) where
  toFun
  | .inl q => handleBody id tail d pk (.inl q)
  | .inr ask => fun s => do
    let z ← signLogged id tail d ask
    return (reply z.answer,recordSign s ask z.mask)

theorem sign_wire (id : String) (pk : PackedPoint) (stream : Bytes → Raw tail)
    (d : Scalar) (hd : d ≠ 0) (key : SchnorrCurve.encode (d • generator) = some pk)
    (ask : WireSign) (st : State tail) :
    simulateQ (fixedWorld id pk stream)
      (Prod.fst <$> (handle id tail d pk (.inr ask)).run st) =
      pure (reply (signChecked (profile id stream) (be 66 d.val) ask.2.val ask.1.val)) := by
  have eq := congrArg (fun p : ProbComp (Option Bytes) => reply <$> p)
    (signBody_wire id pk stream d hd key ask)
  rw [← simulateQ_map,← signLogged_erase,map_pure] at eq
  refine Eq.trans ?_ eq
  congr 1

-- A bad header or length rejects before any verification query.
def check (pk : PackedPoint) (m : Msg) (wire : Bytes) : OracleComp (Frontend tail) Bool :=
  match Compact.decode wire with
  | none => pure false
  | some full => verifyBody pk m full

theorem check_wire (id : String) (pk : PackedPoint) (stream : Bytes → Raw tail)
    (m : Msg) (wire : Bytes) :
    simulateQ (fixedWorld id pk stream) (check pk m wire) =
      pure (Compact.verify (profile id stream) pk.val m.val wire) := by
  unfold check Compact.verify
  cases Compact.decode wire with
  | none => exact simulateQ_pure _ _
  | some full => exact verifyBody_wire id pk stream m full

private theorem check_expand (pk : PackedPoint) (m : Msg) (wire : Bytes) :
    verifyBody (tail := tail) pk m (expand wire) = check pk m wire := by
  unfold check expand
  cases Compact.decode wire <;> rfl

def game (id : String) (pk : PackedPoint) (d : Scalar) (a : WireAdversary tail) :
    OracleComp (Frontend tail) (Bool × DynamicLog) := do
  let ((m,wire),s) ← (simulateQ (handle id tail d pk) (a pk)).run (State.empty tail)
  let ok ← check pk m wire
  return (decide (m ∉ s.seen) && ok,⟨s.auxLog,s.rawLog⟩)

theorem game_eq (id : String) (pk : PackedPoint) (d : Scalar) (a : WireAdversary tail) :
    frontendGame id pk tail d (adapt a) = game id pk d a := by
  have eq : simulateQ (handleLogged id tail d pk) (simulateQ (forward tail) (a pk)) =
      simulateQ (handle id tail d pk) (a pk) := by
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply _ (a pk)
    rintro (q | ask)
    · simp only [forward,QueryImpl.mk_apply,simulateQ_spec_query,handleLogged,handle]
    · simp only [forward,QueryImpl.mk_apply,simulateQ_map,simulateQ_spec_query]
      apply StateT.ext
      intro s
      rw [StateT.run_map]
      simp [handleLogged,handle,StateT.run]
  simp only [frontendGame,adapt,simulateQ_map,eq,StateT.run_map,bind_map_left,game,check_expand]

local instance : Fintype Point := Fintype.ofFinite _
local instance : DecidableEq Point := Classical.decEq _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : SampleableType Point := SampleableType.ofFintype _
local instance : Nonempty WireKey := ⟨⟨1,one_ne_zero⟩⟩
local instance : SampleableType WireKey := SampleableType.ofFintype _

def win (id : String) (a : WireAdversary tail) (d : WireKey) : ProbComp Bool :=
  match SchnorrCurve.encode (d.val • generator) with
  | none => pure false
  | some pk => Prod.fst <$> (simulateQ (singleFrontend id pk tail) (game id pk d.val a)).run' ∅

def advantage (id : String) (a : WireAdversary tail) : ℝ≥0∞ :=
  Pr{let b ← ($ᵗ WireKey) >>= win id a}[b = true]

theorem advantage_eq (id : String) (a : WireAdversary tail) :
    advantage id a = wireAdvantage id tail (adapt a) := by
  have same : win id a = wireWin id tail (adapt a) := by
    funext d
    unfold win wireWin
    cases SchnorrCurve.encode (d.val • generator) with
    | none => rfl
    | some pk => simp only [byteGame_raw,game_eq]
  rw [advantage,wireAdvantage,same]

theorem compact_euf_cma (id : String) (a : WireAdversary tail) (qS qH : Nat)
    (hS : ∀ pk, (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : ∀ pk, (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    let h := qH + qS + 1
    let eps := adjusted (advantage id a) (wideLoss qS qH) -
      ((qS : ℝ≥0∞) * (qS + (h : ℝ≥0∞)) * (n : ℝ≥0∞)⁻¹)
    eps * (eps / (h + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤
      Pr{let x ← dlogExperiment generator (asDLog (FiatShamir.cmaReduction
        proto keyGen Bytes (P521.Short.simulator generator codec embed)
        (augmentedAdversary id tail (adapt a)) h))}[x = true] := by
  rw [advantage_eq]
  exact wire_euf_cma id tail (adapt a) qS qH
    (fun pk => budget a pk true qS (hS pk)) (fun pk => budget a pk false qH (hH pk))

end
end P521.Spec.SchnorrAdapter.CompactWire
