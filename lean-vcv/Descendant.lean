import HardenedMulti

namespace P521.Spec.HDOracle.Multi

def childAddress (id : String) (p : Node) (i : Nat) : Bytes :=
  let hard := i ≥ 2^31
  let data := if hard then be 66 p.1 else packedParent p.1
  let label := if hard then "hd/hardened" else "hd/normal"
  Security.query id 130 label [p.2, data, be 4 i]

private theorem reply_eq (s : Profile) (p : Node) (i : Nat) (valid : i < 2^32) :
    independentChild p.1 (fun _ => s.expand (childAddress s.id p i) 130) =
      privateChild s p i := by
  change (if (child s p i).1 ≠ 0 then some (child s p i) else none) = _
  simp only [privateChild, guard, ite_eq_left valid, pure_bind]
  split <;> rfl

/-- Once a sibling is exposed, every further step uses a raw XOF query.
    The continuation sees only the final node or a rejection. -/
def descend (id : String) (parent : Option Node) (path : List Nat)
    (next : Option Node → Strategy) : Strategy :=
  match parent, path with
  | none, _ => next none
  | some p, [] => next (some p)
  | some p, i :: tail =>
    if i < 2^32 then
      .ask (childAddress id p i) 130 fun buf =>
        descend id (independentChild p.1 (fun _ => buf)) tail next
    else next none

/-- The query that produces a zero child stays in the log. An out-of-range
    index fails before the oracle is called. -/
def walkLog (s : Profile) (parent : Option Node) (path : List Nat)
    (log : List Bytes) : Option Node × List Bytes :=
  match parent, path with
  | none, _ => (none, log)
  | some p, [] => (some p, log)
  | some p, i :: tail =>
    if i < 2^32 then
      walkLog s (privateChild s p i) tail (childAddress s.id p i :: log)
    else (none, log)

theorem walkLog_result (s : Profile) (parent : Option Node) (path : List Nat)
    (log : List Bytes) :
    (walkLog s parent path log).1 =
      parent.bind fun p => (Spec.walk (privateChild s) p path).toOption := by
  induction path generalizing parent log with
  | nil => cases parent <;> rfl
  | cons i tail ih =>
    cases parent with
    | none => rfl
    | some p =>
      rw [walkLog, Option.bind_some, Spec.walk]
      split
      · rw [ih]
        cases privateChild s p i <;> rfl
      · rename_i invalid
        have reject : privateChild s p i = none := by
          simp only [privateChild, guard, ite_eq_right invalid]
          rfl
        rw [reject]
        rfl

theorem walkLog_length (s : Profile) (parent : Option Node) (path : List Nat)
    (log : List Bytes) :
    (walkLog s parent path log).2.length ≤ log.length + path.length := by
  induction path generalizing parent log with
  | nil => cases parent <;> simp [walkLog]
  | cons i tail ih =>
    cases parent with
    | none => simp [walkLog]
    | some p =>
      rw [walkLog]
      split
      · simpa only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] using
          ih (privateChild s p i) (childAddress s.id p i :: log)
      · exact Nat.le_add_right _ _

theorem play_descend {α : Type} (fresh : Fresh α) (s : Profile)
    (parent : Option Node) (path : List Nat) (log : List Bytes) (cache : Cache)
    (coins : List α) (next : Option Node → Strategy) :
    play fresh s log cache coins (descend s.id parent path next) =
      play fresh s (walkLog s parent path log).2 cache coins
        (next (walkLog s parent path log).1) := by
  induction path generalizing parent log with
  | nil => cases parent <;> rfl
  | cons i tail ih =>
    cases parent with
    | none => rfl
    | some p =>
      rw [descend, walkLog]
      split
      · rename_i valid
        rw [play, reply_eq s p i valid, ih]
      · rfl

end P521.Spec.HDOracle.Multi
