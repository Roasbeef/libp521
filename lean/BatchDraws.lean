import Drafts
import WeightModel

namespace P521.Spec.Batch

abbrev WireItem := Bytes × Bytes × Bytes

-- Use the actual input position on both sides. In particular, two
-- identical equations can carry different sampled coefficients.
def orderedDraws (items : List WireItem) (draws : List Bytes)
    (rows : List WeightedRow) (weights : List Nat) : Prop :=
  items.length = rows.length ∧
  (∀ i (hi : i < items.length) (hj : i < rows.length),
    let item := items[i]
    let row := rows[i]
    ∃ r s, item.2.2 = r ++ s ∧ item.1.size = 66 ∧ r.size = 66 ∧ s.size = 66 ∧
      prepare shake item.1 item.2.1 r s = some row.1) ∧
  draws.length + 1 = rows.length ∧ draws.mapM coefficient = some weights ∧
  1 :: weights = rows.map Prod.snd ∧ ∀ r ∈ rows, r.2 < n

end P521.Spec.Batch
