import MuSigAGMStages

/-!
Fix one seed per move, indexed by the number of moves left after it.
Only publication reads that seed. Equal seeds may repeat, and either
hash may reduce to zero. The transcript equality needs no freshness
or distribution hypothesis on these draws.
-/
namespace P521.Spec.Security.MuSig.AGM.NonceTape

open SchnorrCurve OracleComp Live.RawChallenge.Reservations Bridge
noncomputable section

set_option exponentiation.threshold 2048

variable {q : Nat}

def tape (sp : Profile) (d : Forgery.Key) (seeds : Fin q → Seed) : Tape q :=
  fun i => drawAt sp d.val (be 32 (seeds i).val)

def step (sp : Profile) (d : Forgery.Key) (seed : Seed) (book : Book) : Move → Event × Book
  | .publish => publish book (reserve sp d.val.val (be 32 seed.val))
  | .bind h ctx i bound => bindPair sp book h ctx i bound
  | .sign h m pairs =>
    match book[h]? with
    | some (.ready t) =>
      release book h t.group.pk m (attempt sp (some t) d.val.val m pairs).2
    | _ => (.rejected,book)

/-- Sampling an extra seed on a bind or sign leaves the step distribution unchanged. -/
theorem draftStep_eq (sp : Profile) (d : Forgery.Key) (book : Book) (cmd : Move) :
    (fun u => step sp d u book cmd) <$> ($ᵗ Seed) =ᵈ draftStep sp d.val.val book cmd := by
  cases cmd with
  | publish => rfl
  | bind => exact EvalDistEq.map_const _ _
  | sign h m pairs =>
    simp only [step,draftStep]
    cases book[h]? with
    | none => exact EvalDistEq.map_const _ _
    | some e => cases e <;> exact EvalDistEq.map_const _ _

/-- A zero draw rejects the publication and leaves the book unchanged on both sides. -/
theorem step_eq (sp : Profile) (d : Forgery.Key) (seed : Seed) (book : Book) (cmd : Move) :
    step sp d seed book cmd = draft sp d.val (drawAt sp d.val (be 32 seed.val)) book cmd := by
  cases cmd with
  | publish =>
    rw [step,draft,supplied_eq_reserve sp d.val d.property _ (by simp [be])]
  | bind | sign => rfl

def play (sp : Profile) (d : Forgery.Key) (seeds : Fin q → Seed) (move : Log → Move) :
    (k : Nat) → k ≤ q → Log → Book → Log
  | 0, _, log, _ => log
  | k+1, lt, log, book =>
    let cmd := move log
    let result := step sp d (seeds ⟨k,lt⟩) book cmd
    play sp d seeds move k (Nat.le_of_succ_le lt) ((cmd,result.1) :: log) result.2

theorem play_eq (sp : Profile) (d : Forgery.Key) (seeds : Fin q → Seed)
    (move : Log → Move) (k : Nat) (le : k ≤ q) (log : Log) (book : Book) :
    play sp d seeds move k le log book =
      Single.playLog sp d.val (tape sp d seeds) move k le log book := by
  induction k generalizing log book with
  | zero => rfl
  | succ k ih =>
    rw [play,Single.playLog,step_eq]
    exact ih _ _ _

def Win (sp : Profile) (d : Forgery.Key) (seeds : Fin q → Seed) (a : Single.Strategy q) : Prop :=
  let pk := pack (base d.val.val)
  let log := play sp d seeds (a.move pk) q le_rfl [] []
  let sub := a.submit pk log
  wins sp pk log sub.out = true ∧
    Single.Represents pk (d.val • generator) (OMDL.publish ∘ tape sp d seeds) log sub

theorem win_iff (sp : Profile) (d : Forgery.Key) (seeds : Fin q → Seed) (a : Single.Strategy q) :
    Win sp d seeds a ↔ Single.Win sp d (tape sp d seeds) a := by
  simp only [Win,Single.Win,play_eq]

end
end P521.Spec.Security.MuSig.AGM.NonceTape
