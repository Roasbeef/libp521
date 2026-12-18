import SchnorrWireLog
import SchnorrDynamicLog

/-! The byte-side EUF-CMA experiment before choosing the shared,
    split, or reweighted oracle runtime. -/
namespace P521.Spec.SchnorrAdapter
open SchnorrCurve.Short256

open OracleComp OracleSpec SchnorrRoute SchnorrCurve Security

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

def verifyBody {tail : Nat} (pk : PackedPoint) (m : Msg) (sig : Bytes) :
    OracleComp (Frontend tail) Bool :=
  match unpack sig with
  | some (some r,z) => do
    let e ← askCell (.inr (m,some r))
    return proto.verify (point pk) (some r) (first32 e) z
  | _ => pure false

theorem verifyBody_wire (id : String) (pk : PackedPoint) {tail : Nat} (stream : Bytes → Raw tail)
    (m : Msg) (sig : Bytes) :
    simulateQ (fixedWorld id pk stream) (verifyBody pk m sig) =
      pure (verify (profile id stream) pk.val m.val sig) := by
  unfold verifyBody
  cases h : unpack sig with
  | none =>
    have reject : verify (profile id stream) pk.val m.val sig = false := by
      cases e : verify (profile id stream) pk.val m.val sig with
      | false => rfl
      | true =>
        have impossible := unpack_verify (profile id stream) pk m.val sig e
        obtain ⟨r,z,existence,_⟩ := impossible
        rw [h] at existence
        contradiction
    simp only [simulateQ_pure,reject]
  | some s =>
    have ⟨enc,nonempty⟩ := unpack_exact sig s h
    obtain ⟨r,z⟩ := s
    cases r with
    | none => contradiction
    | some r =>
      have wire : r.val ++ be 66 z.val = sig := Option.some.inj enc
      have scalar : embed (first32 (stream (encodeCell id pk (.inr (m,some r)))).1) =
          challenge (profile id stream) pk.val m.val r.val := by
        unfold challenge shortChallenge embed
        rw [derive_eq]
        exact congrArg (fun v : Nat => (v : Scalar))
          (first32_prefix (stream (encodeCell id pk (.inr (m,some r))))).symm
      simp only [simulateQ_bind,simulateQ_pure,askCell,HasQuery.query,simulateQ_spec_query,fixedWorld,
        pure_bind,proto,P521.Short.sigma,scalar]
      rw [← wire]
      congr 1
      rw [Bool.eq_iff_iff,decide_eq_true_eq,verify_valid]
      rfl

def frontendGame (id : String) (pk : PackedPoint) (tail : Nat) (d : Scalar)
    (a : WireAdversary tail) : OracleComp (Frontend tail) (Bool × DynamicLog) := do
  let ((m,sig),s) ← (simulateQ (handleLogged id tail d pk) (a pk)).run (State.empty tail)
  let ok ← verifyBody pk m sig
  return (decide (m ∉ s.seen) && ok,⟨s.auxLog,s.rawLog⟩)

def byteGame (id : String) (pk : PackedPoint) (tail : Nat) (d : Scalar)
    (a : WireAdversary tail) : OracleComp (PrefixWorld tail) (Bool × DynamicLog) :=
  simulateQ (compilePrefix id pk tail) (frontendGame id pk tail d a)

theorem byteGame_raw (id : String) (pk : PackedPoint) (tail : Nat) (d : Scalar)
    (a : WireAdversary tail) :
    simulateQ TwoRoleOracle.rawBare (byteGame id pk tail d a) =
      simulateQ (singleFrontend id pk tail) (frontendGame id pk tail d a) :=
  compile_shared id pk tail _

end
end P521.Spec.SchnorrAdapter
