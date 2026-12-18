import MuSigAGMLazyVerify
import MuSigAGMLazyDeclare

/-!
After submission, reconstruct the verifier's raw replies for the
first-use declaration rule. The peer never sees the audit result.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp SchnorrCurve FirstUse Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw)
noncomputable section
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000

variable {tail q : Nat}

private def weightReads (tail : Nat) (id : String) (digest : Bytes) (keys : List Bytes)
    (indices : List (Fin keys.length)) : OracleComp (Bytes →ₒ Raw tail) (List Step) :=
  indices.mapM fun i => do
    let fields := [digest,keys.get i]
    let reply ← readBytes tail id 66 "musig/weight" fields
    return .read (Security.query id 66 "musig/weight" fields) reply

private theorem weightReads_fixed (stream : Bytes → Raw tail) (id : String) (keys : List Bytes)
    (indices : List (Fin keys.length)) :
    let sp := streamProfile id stream
    simulateQ (fixed stream) (weightReads tail id (Triple.keyDigest sp keys) keys indices) =
      pure (indices.map fun i =>
        let x := weightAddress sp keys i
        Step.read x (sp.expand x 66)) := by
  intro sp
  unfold weightReads
  induction indices with
  | nil => simp
  | cons i is ih =>
    rw [List.mapM_cons,List.map_cons]
    simp only [simulateQ_bind,readBytes_fixed,pure_bind,simulateQ_pure,ih]
    rfl

/-- Mentions uses only the profile ID and the submitted list digest.
    The declaration rule receives the raw replies in the trace. -/
def audit (tail : Nat) (id : String) (declare : FirstUse.Declare q) (d : Forgery.Key)
    (uv : Bridge.Tape q) (log : Log) (sub : Single.Submission q) (trace : List FirstUse.Step) :
    OracleComp (Bytes →ₒ Raw tail) Prop := do
  let pk := pack (base d.val.val)
  let some agg ← eligibleQ tail id pk log sub.out | return False
  let keys := sub.out.ctx.keys
  let digest ← readBytes tail id 64 "musig/list" [keys.foldl (· ++ ·) #[]]
  let indices := (List.finRange keys.length).filter fun i => i.val != 1
  let weights ← weightReads tail id digest keys indices
  let reply ← readBytes tail id 32 "schnorr/challenge"
    [sub.out.nonce.val,agg.val,sub.out.message]
  let x := address id (sub.out.message,agg,sub.out.nonce)
  let reads := Step.read (Shared.digestAddress id keys) digest :: weights ++ [.read x reply]
  return FirstUse.Covered ⟨id,fun _ _ => digest⟩ pk (d.val • generator) (OMDL.publish ∘ uv)
    log sub declare (trace ++ reads)

theorem audit_fixed (stream : Bytes → Raw tail) (id : String) (declare : FirstUse.Declare q)
    (d : Forgery.Key) (uv : Bridge.Tape q) (log : Log) (sub : Single.Submission q)
    (trace : List FirstUse.Step) :
    simulateQ (fixed stream) (audit tail id declare d uv log sub trace) =
      pure (∃ agg, eligible (streamProfile id stream) (pack (base d.val.val)) log sub.out =
        some agg ∧ FirstUse.Covered (streamProfile id stream) (pack (base d.val.val))
          (d.val • generator) (OMDL.publish ∘ uv) log sub declare
          (trace ++ Shared.verifierReads (streamProfile id stream) sub.out agg)) := by
  rw [audit,simulateQ_bind,eligible_fixed,pure_bind]
  cases eligible (streamProfile id stream) (pack (base d.val.val)) log sub.out with
  | none => simp
  | some agg =>
    simp only [Option.some.injEq,exists_eq_left',simulateQ_bind,readBytes_fixed,pure_bind]
    rw [← Triple.keyDigest,weightReads_fixed,pure_bind,simulateQ_pure]
    let sp := streamProfile id stream
    let keys := sub.out.ctx.keys
    have mentions (p : Bytes) :
        Mentions ⟨id,fun _ _ => Triple.keyDigest sp keys⟩ keys p = Mentions sp keys p :=
      Mentions.congr p rfl rfl
    unfold sp keys at mentions
    simp only [FirstUse.Covered,mentions]
    rfl

end
end P521.Spec.Security.MuSig.AGM.Lazy
