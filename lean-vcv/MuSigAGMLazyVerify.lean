import MuSigAGMLazyRoster

/-!
Check the submitted signature against the final tweaked key. A released
share for that key and message rules out a win even if the peer submits
a different roster or tweak list.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec SchnorrCurve FiatShamir Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw)
noncomputable section
set_option exponentiation.threshold 2048

variable {tail : Nat}

def eligibleQ (tail : Nat) (id : String) (pk : Bytes) (log : Log) (out : Output) :
    OracleComp (Bytes →ₒ Raw tail) (Option PackedPoint) := by
  classical
  exact do
    if pk ∈ out.ctx.keys then
      let result ← Lazy.build tail id out.ctx
      return (do
        let g ← result
        guard (¬ ∃ cmd h z, (cmd,Event.released h g.pk out.message z) ∈ log)
        SchnorrAdapter.decode g.pk : Option PackedPoint)
    else return none

theorem eligible_fixed (stream : Bytes → Raw tail) (id : String) (pk : Bytes)
    (log : Log) (out : Output) :
    simulateQ (fixed stream) (eligibleQ tail id pk log out) =
      pure (eligible (streamProfile id stream) pk log out) := by
  unfold eligibleQ eligible
  split
  · rename_i mem
    rw [guard,ite_eq_left mem,pure_bind,simulateQ_bind,build_fixed,pure_bind,simulateQ_pure]
  · rename_i absent
    rw [guard,ite_eq_right absent,simulateQ_pure]
    rfl

def check (tail : Nat) (id : String) (pk : Bytes) (log : Log) (out : Output) :
    OracleComp (Bytes →ₒ Raw tail) Bool := do
  let some k ← eligibleQ tail id pk log out | return false
  let e ← readHash tail id "schnorr/challenge" [out.nonce.val,k.val,out.message]
  return rSigma.verify (lift (some k)) (some out.nonce) (e : Scalar) out.response

local instance : DecidableEq Point := Classical.decEq _

theorem check_fixed (stream : Bytes → Raw tail) (id : String) (pk : Bytes) (log : Log)
    (out : Output) :
    simulateQ (fixed stream) (check tail id pk log out) =
      pure (wins (streamProfile id stream) pk log out) := by
  rw [check,simulateQ_bind,eligible_fixed,pure_bind,wins]
  cases eligible (streamProfile id stream) pk log out with
  | none => rw [simulateQ_pure]
  | some k =>
    rw [simulateQ_bind,readHash_fixed,pure_bind,simulateQ_pure]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [verify_valid]
    exact ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩

end
end P521.Spec.Security.MuSig.AGM.Lazy
