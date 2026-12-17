import MuSigAGMLazyTrial
import MuSigAGMLazyOverride
import MuSigAGMLazyMatch

/-!
First ask for the nonce addresses of every move. We can do this even
when a seed repeats or the peer probes the same address. Keep the
resulting cache and run the trial against an independent oracle with
those entries filled in. Every step so far preserves the output law.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {tail q r : Nat} {α : Type}

theorem cached_law {xs : List Bytes} (p : OracleComp (Bytes →ₒ Raw tail) α)
    (c : Cache tail) (ok : Covers xs p) :
    (simulateQ (Bytes →ₒ Raw tail).randomOracle p).run' c =ᵈ
      (streams tail xs >>= fun s => simulateQ (fixed (complete c s)) p) := by
  have same : Covers xs (simulateQ (override c) p) := by
    intro s t agree
    rw [override_fixed,override_fixed]
    apply ok
    intro x hx
    simp only [complete,agree x hx]
  rw [run_override,streams,bind_map_left]
  refine (fill_law xs _ (fun _ => default) same).trans ?_
  apply EvalDistEq.bind_right
  intro z
  rw [override_fixed]

def prefetched (tail : Nat) (id : String) (d : Forgery.Key) (seeds : Fin q → Seed) :=
  (simulateQ (Bytes →ₒ Raw tail).randomOracle (prefetchTape tail id d seeds)).run ∅

def overlay (id : String) (src : ProbComp (Bytes → Raw tail)) (d : Forgery.Key)
    (seeds : Fin q → Seed) : ProbComp (Transfer.Input tail q) := do
  let v ← prefetched tail id d seeds
  let s ← src
  return ⟨d,id,complete v.2 s,seeds⟩

def inputs (id : String) (src : ProbComp (Bytes → Raw tail)) (q : Nat) := do
  let d ← Single.keyDraw
  let seeds ← NonceTape.seedDraw q
  overlay id src d seeds

variable (b : Probes.Player q r) (id : String)

def represented (z : Transfer.Input tail q) :=
  NonceTape.Win z.sp z.d z.seeds (Probes.strategy b z.sp)

theorem declared_win (declare : FirstUse.Declare q) (z : Transfer.Input tail q)
    (win : Transfer.accepted b z) (covered : Transfer.declared b z declare) :
    represented b z := by
  obtain ⟨_,_,decl⟩ := covered
  unfold represented NonceTape.Win
  simp only [NonceTape.play_eq]
  exact ⟨win,decl.represents⟩

end
end P521.Spec.Security.MuSig.AGM.Lazy
