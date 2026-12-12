import PointModel

namespace P521.Spec.Batch

-- Parameterize the loop by two projections so that Goose can use its
-- own term type. Each occupied bucket contains a projective point.
abbrev Slots := Nat → Option Triple

variable {α : Type} (scalar : α → Nat) (point : α → Triple)

def insertTerm (j : Nat) (b : Slots) (t : α) : Slots :=
  let digit := scalar t / 16^j % 16
  fun i => if digit = 0 ∨ digit ≠ i then b i else
    some (match b i with
    | none => point t
    | some q => q.sum (point t))

def walk (b : Slots) (start : Triple) : Nat → Triple × Triple
  | 0 => (⟨0,1,0⟩, start)
  | i+1 =>
    let (running,acc) := walk b start i
    let next := match b (15-i) with
      | none => running
      | some q => running.sum q
    (next,if next.z = 0 then acc else acc.sum next)

def scan (xs : List α) : Nat → Triple
  | 0 => ⟨0,1,0⟩
  | i+1 =>
    let j := 130-i
    let b := xs.foldl (insertTerm scalar point j) (fun _ => none)
    let q := scan xs i
    (walk b (if j = 130 then q else q.twice.twice.twice.twice) 15).2

end P521.Spec.Batch
