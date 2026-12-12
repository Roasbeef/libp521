import BatchDraws

namespace P521.Spec.Batch

-- Missing Go pointers are rejected before there is a wire item.
-- For present items, retain the two signature halves from preparation.
def parsesAs (item : WireItem) (ok : Bool) :=
  ∃ r s, item.2.2 = r ++ s ∧ item.1.size = 66 ∧ r.size = 66 ∧ s.size = 66 ∧
    (prepare shake item.1 item.2.1 r s).isSome = ok

-- A failed read contributes its partial byte string, including the
-- empty string at EOF. A missing reader contributes no draws.
def manyTrace {α : Type} (scalar : α → Nat) (point : α → Triple)
    (items : List WireItem) (draws : List Bytes) (result : Option Bool) : Prop :=
  (result = some false ∧ draws = [] ∧ ∃ item ∈ items, parsesAs item false) ∨
  (result = none ∧ 2 ≤ items.length ∧ (∀ item ∈ items, parsesAs item true) ∧
    (draws = [] ∨ ∃ ds b, draws = ds ++ [b] ∧ ds.length + 1 < items.length ∧
      coefficient b = none)) ∨
  (∃ rows weights ts ok, orderedDraws items draws rows weights ∧
    weightedCheck scalar point ts rows ok ∧ result = some ok)

end P521.Spec.Batch
