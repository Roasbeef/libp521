import MuSigAGMFirstUse
import MuSigAGMNonceDraw

/-!
Each decision can inspect all earlier peer probes and completed moves.
Every new read spends one unit even if the peer repeats an address or
changes only the requested width. Replaying the trace against a second
profile needs agreement only on the path taken in the first profile.
-/
namespace P521.Spec.Security.MuSig.AGM.Probes

open FirstUse Live.RawChallenge.Reservations
noncomputable section

variable {q r : Nat} {α : Type}

inductive Tree (α : Type) : Nat → Type where
  | done {r : Nat} (out : α) : Tree α r
  | ask {r : Nat} (addr : Bytes) (width : Nat) (next : Bytes → Tree α r) : Tree α (r+1)

def Tree.run (sp : Profile) : {r : Nat} → Tree α r → α × List Step
  | _, .done out => (out,[])
  | _, .ask addr w next =>
    let reply := sp.expand addr w
    let rest := (next reply).run sp
    (rest.1,.read addr reply :: rest.2)

def addresses (t : List Step) : List Bytes :=
  t.filterMap fun
    | .read addr _ => some addr
    | .move _ _ => none

private theorem addresses_append (s t : List Step) :
    addresses (s ++ t) = addresses s ++ addresses t := by
  simp [addresses]

private theorem log_append (s t : List Step) :
    publicLog (s ++ t) = publicLog t ++ publicLog s := by
  simp [publicLog]

theorem Tree.count (sp : Profile) (tree : Tree α r) :
    (addresses (tree.run sp).2).length ≤ r := by
  induction tree with
  | done => simp [run,addresses]
  | ask x w next ih => simpa [run,addresses] using ih (sp.expand x w)

theorem Tree.reads (sp : Profile) (tree : Tree α r) : publicLog (tree.run sp).2 = [] := by
  induction tree with
  | done => rfl
  | ask x w next ih => simpa [run,publicLog] using ih (sp.expand x w)

theorem Tree.stable (sp tp : Profile) (tree : Tree α r)
    (eq : ∀ x ∈ addresses (tree.run sp).2, ∀ w, sp.expand x w = tp.expand x w) :
    tree.run tp = tree.run sp := by
  induction tree with
  | done => rfl
  | ask x w next ih =>
    change ∀ y ∈ x :: addresses ((next (sp.expand x w)).run sp).2,
      ∀ v, sp.expand y v = tp.expand y v at eq
    have reply := eq x List.mem_cons_self w
    have rest := ih (sp.expand x w) (fun y mem => eq y (List.mem_cons_of_mem _ mem))
    simp only [run,← reply,rest]

structure Player (q r : Nat) where
  move : Bytes → Log → List Step → Tree Move r
  submit : Bytes → Log → List Step → Tree (Single.Submission q) r

/-- Reconstruct the prior reads at each decision from the completed
    log. For a supplied log, keep the move and event recorded there. -/
def history (a : Player q r) (sp : Profile) (pk : Bytes) : Log → List Step
  | [] => []
  | e :: log =>
    let past := history a sp pk log
    past ++ ((a.move pk log past).run sp).2 ++ [.move e.1 e.2]

def strategy (a : Player q r) (sp : Profile) : Single.Strategy q where
  move pk log := ((a.move pk log (history a sp pk log)).run sp).1
  submit pk log := ((a.submit pk log (history a sp pk log)).run sp).1

/-- Include the submission probes. Internal signer and verifier
    queries belong to the corresponding protocol steps. -/
def transcript (a : Player q r) (sp : Profile) (pk : Bytes) (log : Log) : List Step :=
  let past := history a sp pk log
  past ++ ((a.submit pk log past).run sp).2

def queries (a : Player q r) (sp : Profile) (pk : Bytes) (log : Log) : List Bytes :=
  addresses (transcript a sp pk log)

theorem publicLog_transcript (a : Player q r) (sp : Profile) (pk : Bytes) (log : Log) :
    publicLog (transcript a sp pk log) = log := by
  have aux : publicLog (history a sp pk log) = log := by
    induction log with
    | nil => rfl
    | cons e log ih =>
      simp only [history,log_append,Tree.reads,List.nil_append,ih]
      rfl
  simp only [transcript,log_append,Tree.reads,List.nil_append,aux]

theorem count (a : Player q r) (sp : Profile) (pk : Bytes) (log : Log) :
    (queries a sp pk log).length ≤ (log.length+1)*r := by
  have aux : (addresses (history a sp pk log)).length ≤ log.length*r := by
    induction log with
    | nil => simp [history,addresses]
    | cons e log ih =>
      have none : addresses [.move e.1 e.2] = [] := rfl
      simp only [history,addresses_append,none,List.append_nil,List.length_append,
        List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add ih (Tree.count sp _)
  simp only [queries,transcript,addresses_append,List.length_append,Nat.succ_mul]
  exact Nat.add_le_add aux (Tree.count sp _)

private theorem history_stable (a : Player q r) (sp tp : Profile) (pk : Bytes) (log : Log)
    (eq : ∀ x ∈ addresses (history a sp pk log), ∀ w, sp.expand x w = tp.expand x w) :
    history a tp pk log = history a sp pk log ∧
    ∀ l e, e :: l <:+ log → (strategy a tp).move pk l = (strategy a sp).move pk l := by
  induction log with
  | nil => simp [history]
  | cons entry log ih =>
    simp only [history,addresses_append,List.mem_append] at eq
    obtain ⟨same,old⟩ := ih fun x mem => eq x (Or.inl (Or.inl mem))
    have tree := Tree.stable sp tp (a.move pk log (history a sp pk log))
      (fun x mem => eq x (Or.inl (Or.inr mem)))
    refine ⟨by simp only [history,same,tree],?_⟩
    intro l e suffix
    rcases List.suffix_cons_iff.mp suffix with full | prior
    · obtain rfl := (List.cons.inj full).2
      simp only [strategy,same,tree]
    exact old l e prior

private theorem agreement (a : Player q r) (sp tp : Profile) (pk : Bytes) (log : Log)
    (eq : ∀ x ∈ queries a sp pk log, ∀ w, sp.expand x w = tp.expand x w) :
    transcript a tp pk log = transcript a sp pk log ∧
    NonceTape.SamePeer pk (strategy a tp) (strategy a sp) log := by
  simp only [queries,transcript,addresses_append,List.mem_append] at eq
  obtain ⟨same,old⟩ := history_stable a sp tp pk log (fun x mem => eq x (Or.inl mem))
  have tree := Tree.stable sp tp (a.submit pk log (history a sp pk log))
    (fun x mem => eq x (Or.inr mem))
  exact ⟨by simp only [transcript,same,tree],old,by simp only [strategy,same,tree]⟩

theorem transcript_stable (a : Player q r) (sp tp : Profile) (pk : Bytes) (log : Log)
    (eq : ∀ x ∈ queries a sp pk log, ∀ w, sp.expand x w = tp.expand x w) :
    transcript a tp pk log = transcript a sp pk log :=
  (agreement a sp tp pk log eq).1

theorem stable (a : Player q r) (sp tp : Profile) (pk : Bytes) (log : Log)
    (eq : ∀ x ∈ queries a sp pk log, ∀ w, sp.expand x w = tp.expand x w) :
    NonceTape.SamePeer pk (strategy a tp) (strategy a sp) log :=
  (agreement a sp tp pk log eq).2

end
end P521.Spec.Security.MuSig.AGM.Probes
