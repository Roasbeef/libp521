import MuSigAGMLazyRoster

/-!
A seed is available at each move, but only publication reads its two
nonce cells. Binding reads the roster and signing reads the binding
coefficient and challenge. All four kinds of read use the same oracle
as the peer. The order of the guards matters on failed requests.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec SchnorrCurve Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {tail : Nat}

private def issue (tail : Nat) (id : String) (d : Nat) (seed : Bytes) :
    OracleComp (Bytes →ₒ Raw tail) (Option Reservation) := do
  if 0 < d ∧ d < n ∧ seed.size = 32 then
    let pk := pack (base d)
    let fields := [seed,be 66 d,pk]
    let u ← readHash tail id (earlyLabel false) fields
    let v ← readHash tail id (earlyLabel true) fields
    return if u ≠ 0 ∧ v ≠ 0 then some ⟨pk,u,v⟩ else none
  else return none

private theorem issue_fixed (stream : Bytes → Raw tail) (id : String) (d : Nat) (seed : Bytes) :
    simulateQ (fixed stream) (issue tail id d seed) =
      pure (reserve (streamProfile id stream) d seed) := by
  by_cases valid : 0 < d ∧ d < n ∧ seed.size = 32
  · simp [issue,reserve,guard,valid,readHash_fixed]
    split <;> rfl
  · simp [issue,reserve,guard,valid]

private def sign (tail : Nat) (id : String) (t : Secrets) (d : Nat)
    (m : Bytes) (ps : List Bytes) : OracleComp (Bytes →ₒ Raw tail) (Option Bytes) := do
  let i := t.position
  let g := t.group
  if (t.message = none ∨ t.message = some m) ∧ ps[i]? = some t.pair ∧
      0 < d ∧ d < n ∧ g.keys[i]? = some (pack (base d)) then
    let round ← prepare tail id g m ps
    return (do
      let r ← round
      let k := (t.first + r.binding*t.second)%n
      let a ← g.weights[i]?
      let s := be 66 (response k r.challenge (a*d))
      let _ ← checkShare g r i s
      return s : Option Bytes)
  else return none

private theorem sign_fixed (stream : Bytes → Raw tail) (id : String) (t : Secrets)
    (d : Nat) (m : Bytes) (ps : List Bytes) :
    simulateQ (fixed stream) (sign tail id t d m ps) =
      pure (share (streamProfile id stream) t d m ps) := by
  by_cases msg : t.message = none ∨ t.message = some m
  · by_cases pair : ps[t.position]? = some t.pair
    · by_cases key : 0 < d ∧ d < n ∧ t.group.keys[t.position]? = some (pack (base d))
      · simp only [sign,share,msg,pair,key,true_and,ite_true,guard_true,pure_bind,
          simulateQ_bind,prepare_fixed,simulateQ_pure]
      · simp only [sign,share,msg,pair,key,true_and,ite_false,guard_true,pure_bind,
          guard_false,simulateQ_pure]
        rfl
    · simp [sign,share,guard,msg,pair]
  · simp [sign,share,guard,msg]

private def attach (book : Book) (h i : Nat) (bound : Option Bytes) :
    Option Roster → Event × Book
  | g => match book[h]?, g with
    | some (.pending r), some group =>
      match (claim (some r) group i bound).2 with
      | none => (.rejected,book.set h .spent)
      | some t => (.bound,book.set h (.ready t))
    | _, _ => (.rejected,book)

def act (tail : Nat) (id : String) (d : Forgery.Key) (seed : Seed) (book : Book) :
    Move → OracleComp (Bytes →ₒ Raw tail) (Event × Book)
  | .publish => publish book <$> issue tail id d.val.val (be 32 seed.val)
  | .bind h ctx i bound => attach book h i bound <$> build tail id ctx
  | .sign h m ps =>
    match book[h]? with
    | some (.ready t) => release book h t.group.pk m <$> sign tail id t d.val.val m ps
    | _ => pure (.rejected,book)

theorem act_fixed (stream : Bytes → Raw tail) (id : String) (d : Forgery.Key)
    (seed : Seed) (book : Book) (cmd : Move) :
    simulateQ (fixed stream) (act tail id d seed book cmd) =
      pure (NonceTape.step (streamProfile id stream) d seed book cmd) := by
  cases cmd with
  | publish => rw [act,simulateQ_map,issue_fixed,map_pure]; rfl
  | bind => rw [act,simulateQ_map,build_fixed,map_pure]; rfl
  | sign h m ps =>
    simp only [act,NonceTape.step]
    cases book[h]? with
    | none => rfl
    | some e =>
      cases e with
      | pending | spent => rfl
      | ready => rw [simulateQ_map,sign_fixed,map_pure]; rfl

end
end P521.Spec.Security.MuSig.AGM.Lazy
