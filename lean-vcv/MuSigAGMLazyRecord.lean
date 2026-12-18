import MuSigAGMLazyAudit
import MuSigAGMLazyObserve
import MuSigAGMLazyStage

/-!
Record the submitted representation and the chronological peer trace
alongside the verdict. After the last decision we can check the
declaration rule on the same oracle. This check is part of the game,
not a condition the Go verifier can evaluate.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec FirstUse Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {tail q r : Nat} {α : Type}

private theorem determined (stream : Bytes → Raw tail) (p : OracleComp (Bytes →ₒ Raw tail) α) :
    ∃ x, simulateQ (fixed stream) p = pure x := by
  induction p using OracleComp.inductionOn with
  | pure x => exact ⟨x,rfl⟩
  | query_bind x k ih =>
    rw [simulateQ_bind,simulateQ_spec_query,fixed_query,pure_bind]
    exact ih _

structure Record (q : Nat) where
  pk : Bytes
  log : Log
  trace : List Step
  sub : Single.Submission q
  verdict : Bool
  declared : Prop

variable (b : Probes.Player q r) (id : String) (declare : Declare q)

def record (z : Transfer.Input tail q) : Record q :=
  ⟨z.pk,Transfer.logOf b z,Probes.transcript b z.sp z.pk (Transfer.logOf b z),
    Transfer.submission b z,verdict b z,Transfer.declared b z declare⟩

/-- The peer gets no further decisions after submission. The audit
    reads the nonce tape to interpret forms over published pairs.
    The support checks exclude every unpublished pair. -/
def inspect (tail : Nat) (d : Forgery.Key) (seeds : Fin q → Seed) :
    OracleComp (Bytes →ₒ Raw tail) (Record q) := do
  let pk := pack (base d.val.val)
  let (log,past) ← play id d seeds b tail q le_rfl [] [] []
  let (sub,reads) ← probes tail (b.submit pk log past)
  let accept ← check tail id pk log sub.out
  let u ← prefetchTape tail id d seeds
  let ok ← audit tail id declare d (NonceTape.suppliedTape u) log sub (past ++ reads)
  return ⟨pk,log,past ++ reads,sub,accept,ok⟩

theorem inspect_fixed (d : Forgery.Key) (seeds : Fin q → Seed) (s : Bytes → Raw tail) :
    simulateQ (fixed s) (inspect b id declare tail d seeds) =
      pure (record b declare ⟨d,id,s,seeds⟩) := by
  have h := play_fixed id d seeds b s q le_rfl [] []
  simp only [Probes.history,NonceTape.play_eq] at h
  obtain ⟨u,read⟩ := determined s (prefetchTape tail id d seeds)
  have same := (prefetch_replies id d seeds s read).tape_eq
  rw [inspect,simulateQ_bind,h,pure_bind,simulateQ_bind,probes_fixed s id,pure_bind,
    simulateQ_bind,check_fixed,pure_bind,simulateQ_bind,read,pure_bind,
    simulateQ_bind,audit_fixed,pure_bind,simulateQ_pure,← same]
  rfl

def audited (tail : Nat) := observe (inspect b id declare tail)

theorem records_eq {xs : List Bytes}
    (all : ∀ d seeds, Covers xs (inspect b id declare tail d seeds)) :
    audited b id declare tail =ᵈ
      record b declare <$> inputs id (streams tail xs) q :=
  observe_overlay id _ _ (inspect_fixed b id declare) all

theorem verdict_eq (tail : Nat) :
    Record.verdict <$> audited b id declare tail =ᵈ online b id tail := by
  obtain ⟨xs,ok,all⟩ := common_cover b id (inspect b id declare tail)
  refine ((records_eq b id declare all).map Record.verdict).trans ?_
  rw [Functor.map_map]
  exact (online_overlay b id ok).symm

theorem missing_eq {xs : List Bytes}
    (all : ∀ d seeds, Covers xs (inspect b id declare tail d seeds)) :
    Pr{let x ← audited b id declare tail}[x.verdict = true ∧ ¬ x.declared] =
      missing b id (streams tail xs) declare := by
  rw [(records_eq b id declare all).prEvent_eq,prEvent_map]
  rfl

theorem audited_bound (tail : Nat) :
    ∃ xs, Enough b id tail xs ∧
      (audited b id declare tail =ᵈ record b declare <$> inputs id (streams tail xs) q) ∧
      Pr{let x ← audited b id declare tail}[x.verdict = true ∧ x.declared] ≤
        cost b id (streams tail xs) declare := by
  obtain ⟨xs,ok,all⟩ := common_cover b id (inspect b id declare tail)
  have eq := records_eq b id declare all
  refine ⟨xs,ok,eq,?_⟩
  rw [eq.prEvent_eq,prEvent_map]
  exact algebraic_bound b id _ declare

end
end P521.Spec.Security.MuSig.AGM.Lazy
