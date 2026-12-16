import Drafts

namespace P521.Spec

-- Reject each invalid step even if later offsets would restore a finite key.
def applyTweaks (g : Roster) (offsets : List Bytes) : Option (Roster × Nat) := do
  let mut q ← unpack g.pk
  let mut t := 0
  for raw in offsets do
    let a := num raw
    guard (raw.size = 66 ∧ a < n)
    q := plus [q,base a]
    guard (q.z ≠ 0)
    t := (t+a)%n
  return ({g with pk := pack q},t)

structure Reservation where
  pk : Bytes
  first : Nat
  second : Nat

def earlyLabel (second : Bool) :=
  if second then "musig/early/nonce2" else "musig/early/nonce1"

-- Neither hash sees the roster, tweaks or message.
def reserve (s : Profile) (d : Nat) (seed : Bytes) : Option Reservation := do
  guard (0 < d ∧ d < n ∧ seed.size = 32)
  let pk := pack (base d)
  let fields := [seed,be 66 d,pk]
  let a := hash s (earlyLabel false) fields
  let b := hash s (earlyLabel true) fields
  guard (a ≠ 0 ∧ b ≠ 0)
  return ⟨pk,a,b⟩

-- Remove the reservation even if the selected key does not match.
def claim (pending : Option Reservation) (g : Roster) (i : Nat) (m : Option Bytes) :
    Option Reservation × Option Secrets :=
  (none, do
    let r ← pending
    guard (g.keys[i]? = some r.pk)
    let pair := pack (base r.first) ++ pack (base r.second)
    return ⟨r.first,r.second,pair,m,g,i⟩)

theorem claim_once (pending : Option Reservation) (g h : Roster) (i j : Nat)
    (m m' : Option Bytes) :
    (claim (claim pending g i m).1 h j m').2 = none := by
  rfl

-- Alice publishes early. Bob generates his pair with the final key and
-- message in hand. Both go through the checked share and wire parsers.
def extendedSession (s : Profile) : Option (List (String × Bytes)) := do
  let m := be 32 1
  let first ← reserve s 3 (be 32 12)
  let group ← roster s [pack (base 3),pack (base 5)]
  let (g,t) ← applyTweaks group [be 66 7,be 66 11]
  let alice ← (claim (some first) g 0 none).2
  let bob ← start s g 1 5 (some m) (be 32 13)
  let pairs := [alice.pair,bob.pair]
  let a ← share s alice 3 m pairs
  let b ← share s bob 5 m pairs
  let r ← prepare s g m pairs
  let sig := pack r.nonce ++ be 66 (response ((num a + num b)%n) r.challenge t)
  guard (verify s g.pk m sig)
  return [("aggregate",g.pk), ("nonceA",alice.pair), ("nonceB",bob.pair),
    ("shareA",a), ("shareB",b), ("combined",sig)]

end P521.Spec
