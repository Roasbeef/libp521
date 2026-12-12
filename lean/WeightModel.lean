import RowModel
import BucketModel

namespace P521.Spec.Batch

abbrev WeightedRow := RawRow × Nat

def contributions (rows : List WeightedRow) :=
  rows.flatMap fun (r,w) => [(w,r.nonce),(w*r.challenge%n,r.key)]

def totalResponse (rows : List WeightedRow) :=
  rows.foldl (fun acc (r,w) => (acc + w*r.response%n)%n) 0

-- The projective equality uses the actual term order of the bucket
-- scan. Each pair of terms must come from the same row and weight.
def weightedCheck {α : Type} (scalar : α → Nat) (point : α → Triple)
    (xs : List α) (rows : List WeightedRow) (ok : Bool) :=
  xs.map (fun x => (scalar x,point x)) = contributions rows ∧
  let a := Triple.accumulate (totalResponse rows) 105
  let b := scan scalar point xs 131
  ok = decide (Triple.mul a.x b.z = Triple.mul b.x a.z ∧
    Triple.mul a.y b.z = Triple.mul b.y a.z)

end P521.Spec.Batch
