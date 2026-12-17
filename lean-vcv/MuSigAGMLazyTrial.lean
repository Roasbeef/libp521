import MuSigAGMLazyPlay
import MuSigAGMLazyVerify
import MuSigAGMLazyCover
import MuSigAGMLazyFill
import MuSigAGMLazyTape

/-!
Run the complete reservation trial with a single lazy oracle. The
oracle sees byte addresses, including the protocol's framed inputs.
Neither key generation nor the seed tape uses this oracle.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {tail q r : Nat} (b : Probes.Player q r) (id : String)

def trial (tail : Nat) (d : Forgery.Key) (seeds : Fin q → Seed) :
    OracleComp (Bytes →ₒ Raw tail) Bool := do
  let pk := pack (base d.val.val)
  let (log,past) ← play id d seeds b tail q le_rfl [] [] []
  let (sub,_) ← probes tail (b.submit pk log past)
  check tail id pk log sub.out

def verdict (z : Transfer.Input tail q) :=
  wins z.sp z.pk (Transfer.logOf b z) (Transfer.submission b z).out

theorem trial_fixed (d : Forgery.Key) (seeds : Fin q → Seed) (stream : Bytes → Raw tail) :
    simulateQ (fixed stream) (trial b id tail d seeds) =
      pure (verdict b ⟨d,id,stream,seeds⟩) := by
  have h := play_fixed id d seeds b stream q le_rfl [] []
  simp only [Probes.history,NonceTape.play_eq] at h
  rw [trial,simulateQ_bind,h,pure_bind,simulateQ_bind,probes_fixed stream id,pure_bind,check_fixed]
  rfl

def online (tail : Nat) : ProbComp Bool := do
  let d ← Single.keyDraw
  let seeds ← NonceTape.seedDraw q
  (simulateQ (Bytes →ₒ Raw tail).randomOracle (trial b id tail d seeds)).run' ∅

/-- The list is a proof device. The online game only samples the
    addresses it actually visits. -/
def Enough (tail : Nat) (xs : List Bytes) :=
  ∀ d seeds, Covers xs (trial b id tail d seeds)

theorem exists_enough (tail : Nat) : ∃ xs, Enough b id tail xs := by
  obtain ⟨xs,ok⟩ := family_cover (fun x : Forgery.Key × (Fin q → Seed) =>
    trial b id tail x.1 x.2)
  exact ⟨xs,fun d seeds => ok (d,seeds)⟩

def streams (tail : Nat) (xs : List Bytes) : ProbComp (Bytes → Raw tail) :=
  (fun v => complete v.2 (fun _ => default)) <$>
    (simulateQ (Bytes →ₒ Raw tail).randomOracle (fill tail xs)).run ∅

/-- Averaging over a single independent distribution of streams
    recovers the original reservation API, including its failures. -/
theorem online_eq {xs : List Bytes} (ok : Enough b id tail xs) :
    online b id tail =ᵈ Transfer.live b id (streams tail xs) := by
  unfold online Transfer.live
  apply EvalDistEq.bind_right
  intro d
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ (fun s =>
    (Probes.trial_seed id s d b).symm))
  simp only [map_eq_pure_bind]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
  apply EvalDistEq.bind_right
  intro seeds
  refine (fill_law xs _ (fun _ => default) (ok d seeds)).trans ?_
  rw [streams,bind_map_left]
  apply EvalDistEq.bind_right
  intro z
  rw [trial_fixed]
  simp only [verdict,Transfer.logOf,Transfer.submission,Transfer.Input.sp,
    Transfer.Input.pk,Transfer.Input.pairs,NonceTape.play_eq]
  exact EvalDistEq.rfl

end
end P521.Spec.Security.MuSig.AGM.Lazy
