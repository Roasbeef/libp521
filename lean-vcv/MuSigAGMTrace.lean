import MuSigAGMSingle
import MuSigReservationBridge

/-!
Return the whole log to the algebraic verifier. Projecting the log to
any scalar recovers the original reservation script. In particular, the
solver sees exactly the same publications, rejections and released shares.
-/
namespace P521.Spec.Security.MuSig.AGM.Single

open OMDL SchnorrCurve OracleComp OracleSpec Live.RawChallenge.Reservations Bridge
noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {q : Nat}

private theorem step_map (sp : Profile) (pk : Bytes) (pairs : Fin q → Point × Point)
    (i : Fin q) (b : Public q) (cmd : Move)
    (next : Event → Public q → Requests q Log) (read : Log → Scalar) :
    read <$> stepPublic sp pk pairs i b cmd next =
      stepPublic sp pk pairs i b cmd (fun e c => read <$> next e c) := by
  cases cmd <;> simp only [stepPublic]
  · split <;> rfl
  · split
    · split <;> rfl
    rfl
  · split
    · simp only [map_bind]
    rfl

def trace (sp : Profile) (pk : Bytes) (pairs : Fin q → Point × Point) (move : Log → Move) :
    (k : Nat) → k ≤ q → Log → Public q → Requests q Log
  | 0, _, log, _ => pure log
  | k+1, lt, log, b =>
    let cmd := move log
    stepPublic sp pk pairs ⟨k,lt⟩ b cmd fun e next =>
      trace sp pk pairs move k (Nat.le_of_succ_le lt) ((cmd,e) :: log) next

theorem project (sp : Profile) (pk : Bytes) (pairs : Fin q → Point × Point)
    (move : Log → Move) (read : Log → Scalar) (k : Nat) (le : k ≤ q)
    (log : Log) (b : Public q) :
    read <$> trace sp pk pairs move k le log b =
      requests sp pk pairs ⟨move,read⟩ k le log b := by
  induction k generalizing log b with
  | zero => simp [trace,requests]
  | succ k ih =>
    rw [trace,requests,step_map]
    simp only [ih]

def playLog (sp : Profile) (x : Scalar) (uv : Tape q) (move : Log → Move) :
    (k : Nat) → k ≤ q → Log → Book → Log
  | 0, _, log, _ => log
  | k+1, lt, log, book =>
    let cmd := move log
    let result := draft sp x (uv ⟨k,lt⟩) book cmd
    playLog sp x uv move k (Nat.le_of_succ_le lt) ((cmd,result.1) :: log) result.2

private theorem observe (sp : Profile) (x : Scalar) (uv : Tape q)
    (move : Log → Move) (read : Log → Scalar) (k : Nat) (le : k ≤ q)
    (log : Log) (book : Book) :
    execute sp x uv ⟨move,read⟩ k le log book = read (playLog sp x uv move k le log book) := by
  induction k generalizing log book with
  | zero => rfl
  | succ k ih => rw [execute,playLog]; exact ih _ _ _

def recorded (sp : Profile) (x : Scalar) (uv : Tape q) (move : Log → Move) :=
  history sp x uv (trace sp (pack (base x.val)) (OMDL.publish ∘ uv) move q le_rfl [] [])
    Finset.univ (fun _ => blank) Finset.univ

theorem recorded_exact (sp : Profile) (x : Scalar) (hx : x ≠ 0) (uv : Tape q)
    (move : Log → Move) :
    (recorded sp x uv move).1 = playLog sp x uv move q le_rfl [] [] := by
  classical
  let actual := playLog sp x uv move q le_rfl [] []
  let read : Log → Scalar := fun t => if t = actual then 1 else 0
  have check := Bridge.compile_exact sp x hx uv ⟨move,read⟩
  unfold Checked.translate peer at check
  rw [Checked.compile_exact _ _ _ _ _ _ (fun _ _ => rfl),generator_raw x hx,
    Option.getD_some,observe] at check
  have same : read (recorded sp x uv move).1 = read actual := by
    rw [recorded,history_eq _ _ _ _ read,project]
    exact check
  by_contra h
  change (recorded sp x uv move).1 ≠ actual at h
  simp [read,h] at same

/-- A log is newest first. A publication with k older entries uses
    position q - 1 - k. A failed publication reveals no point. -/
def seen (log : Log) (i : Fin q) : Prop :=
  ∃ newer older h bytes, log = newer ++ (.publish,Event.published h bytes) :: older ∧
    i.val + 1 + older.length = q

end
end P521.Spec.Security.MuSig.AGM.Single
