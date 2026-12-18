import MuSigAGMLazyAct

/-!
The peer sees its own probe replies and each completed reservation
move. It never sees the book or the oracle's cache. We prove equality
of the log and peer memory together, since the next move can depend
on both.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec FirstUse Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw rawPrefix)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {tail q r : Nat} {α : Type}

def probes (tail : Nat) : {r : Nat} → Probes.Tree α r →
    OracleComp (Bytes →ₒ Raw tail) (α × List Step)
  | _, .done x => pure (x,[])
  | _, .ask x width next => do
    let raw ← (Bytes →ₒ Raw tail).query x
    let ans := rawPrefix raw width
    let (out,reads) ← probes tail (next ans)
    return (out,.read x ans :: reads)

theorem probes_fixed (stream : Bytes → Raw tail) (id : String) (tree : Probes.Tree α r) :
    simulateQ (fixed stream) (probes tail tree) =
      pure (tree.run (streamProfile id stream)) := by
  induction tree with
  | done => rfl
  | ask x w next ih =>
    simp only [probes,simulateQ_bind,simulateQ_spec_query,fixed_query,pure_bind,ih,simulateQ_pure]
    rfl

variable (id : String) (d : Forgery.Key) (seeds : Fin q → Seed) (b : Probes.Player q r)

def play (tail : Nat) : (k : Nat) → k ≤ q → Log → List Step → Book →
    OracleComp (Bytes →ₒ Raw tail) (Log × List Step)
  | 0, _, log, past, _ => pure (log,past)
  | k+1, le, log, past, book => do
    let pk := pack (base d.val.val)
    let (cmd,reads) ← probes tail (b.move pk log past)
    let (answer,next) ← act tail id d (seeds ⟨k,le⟩) book cmd
    play tail k (Nat.le_of_succ_le le) ((cmd,answer) :: log)
      (past ++ reads ++ [.move cmd answer]) next

theorem play_fixed (stream : Bytes → Raw tail) (k : Nat) (le : k ≤ q)
    (log : Log) (book : Book) :
    let sp := streamProfile id stream
    let pk := pack (base d.val.val)
    let final := NonceTape.play sp d seeds ((Probes.strategy b sp).move pk) k le log book
    simulateQ (fixed stream) (play id d seeds b tail k le log (Probes.history b sp pk log) book) =
      pure (final,Probes.history b sp pk final) := by
  induction k generalizing log book with
  | zero => rfl
  | succ k ih =>
    intro sp pk final
    rw [play,simulateQ_bind,probes_fixed stream id,pure_bind,simulateQ_bind,act_fixed,pure_bind]
    exact ih _ _ _

end
end P521.Spec.Security.MuSig.AGM.Lazy
