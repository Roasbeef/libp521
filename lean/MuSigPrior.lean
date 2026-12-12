import MuSigNonceROM
namespace P521.Spec.Security.MuSig

abbrev Seed := Fin (256^32)

def withSeed (s : Session) (u : Seed) : Session := {s with fresh := be 32 u.val}

-- For a transcript fixed before a uniformly random 32-byte seed, at
-- most q seeds hit either address among q prior queries. Each query
-- identifies at most one seed, so no factor of two is necessary.
theorem prior_hits (id : String) (s : Session) (seen : List Bytes)
    (fits : ∀ u b, b ∈ (withSeed s u).fields → b.size < 2^64) :
    ((List.finRange (256^32)).filter fun u =>
      decide ((withSeed s u).request id .first ∈ seen ∨
        (withSeed s u).request id .second ∈ seen)).length ≤ seen.length := by
  let pick (u : Seed) : Slot :=
    if (withSeed s u).request id .first ∈ seen then .first else .second
  let addr (u : Seed) := (withSeed s u).request id (pick u)
  rw [← List.length_map (f := addr)]
  apply List.Nodup.length_le_of_subset
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.filter
    apply List.Pairwise.imp _ (List.nodup_finRange _)
    intro u v ne h
    have eq := congrArg num (same_request (fits u) (fits v) h).2.1
    change num (be 32 u.val) = num (be 32 v.val) at eq
    rw [Triple.num_be _ _ u.isLt, Triple.num_be _ _ v.isLt] at eq
    exact ne (Fin.ext eq)
  · intro q h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    have hit := of_decide_eq_true (List.mem_filter.mp hu).2
    unfold addr pick
    split
    · assumption
    · exact hit.resolve_left (by assumption)

end P521.Spec.Security.MuSig
