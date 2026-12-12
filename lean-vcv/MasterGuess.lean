import SiblingWire

namespace P521.Spec.HDOracle.Multi

open scoped ENNReal

abbrev SeedDraw (w : Nat) := Fin (256^w)

/-- Each raw query in a fixed log matches at most one seed of width w.
    The log may contain repeated requests at different output lengths. -/
theorem guess_bound (s : Profile) (w : Nat) (log : List Bytes) :
    Pr{let z ← $ᵗ SeedDraw w}[HDOracle.query s "hd/master" [be w z.val] ∈ log] ≤
      (log.length : ℝ≥0∞) / (256^w : Nat) := by
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fin]
  gcongr
  refine le_trans ?_ log.toFinset_card_le
  refine Finset.card_le_card_of_injOn
    (fun z : SeedDraw w => HDOracle.query s "hd/master" [be w z.val]) ?_ ?_
  · intro z hz
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
  · intro x _ y _ eq
    simp only [HDOracle.query, Security.query, derive, List.foldl_cons, List.foldl_nil] at eq
    have frames := (Array.append_inj eq rfl).2
    unfold frame at frames
    have h := congrArg num (Array.append_inj frames (by simp [be])).2
    rw [Triple.num_be w _ x.isLt, Triple.num_be w _ y.isLt] at h
    exact Fin.ext h

end P521.Spec.HDOracle.Multi
