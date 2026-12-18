import MuSigAGMWindow

namespace P521.Spec.Security.MuSig.AGM.Shared

open OracleComp OMDL OMDL.Binding

private theorem run_length (next : Binding.Strategy) (k : Nat) (t s : Reads)
    (mem : s ∈ support (Binding.run next k t)) :
    s.length ≤ t.length + k := by
  induction k generalizing t with
  | zero =>
    rw [Binding.run] at mem
    obtain rfl := eq_of_mem_support_pure _ mem
    exact le_rfl
  | succ k ih =>
    rw [Binding.run] at mem
    obtain ⟨_,_,more⟩ := (mem_support_bind_iff _ _ _).mp mem
    split at more
    · exact Nat.le_succ_of_le (ih t more)
    obtain ⟨_,_,later⟩ := (mem_support_bind_iff _ _ _).mp more
    simpa only [List.length_cons,Nat.add_right_comm _ 1 k,Nat.add_assoc] using ih _ later

private theorem install_length {k : Nat} (addr : Fin k → Bytes) (u : Fin k → ChallengeDraw)
    (t : Reads) : (install addr u t).length ≤ t.length + k := by
  rw [install,List.length_append,Nat.add_comm]
  apply Nat.add_le_add_left
  exact (List.length_filter_le _ _).trans_eq (List.length_ofFn)

/-- Each adaptive probe adds at most one entry. The designated reads
    add at most one per roster position and one for the challenge. -/
theorem sample_length {q m l tail : Nat} (p : Plan q m l tail) (pre post : Nat)
    (out : Reads × Reads) (mem : out ∈ support (sample p pre post)) :
    out.2.length ≤ p.past.length + p.roster.encoded.length + pre + 1 + post := by
  unfold sample at mem
  obtain ⟨u,_,more⟩ := (mem_support_bind_iff _ _ _).mp mem
  obtain ⟨t,before,more⟩ := (mem_support_bind_iff _ _ _).mp more
  obtain ⟨s,after,last⟩ := (mem_support_bind_iff _ _ _).mp more
  obtain rfl := eq_of_mem_support_pure _ last
  unfold finish at after
  obtain ⟨v,_,later⟩ := (mem_support_bind_iff _ _ _).mp after
  have roster : (block p u).length ≤ p.past.length + p.roster.encoded.length :=
    install_length _ _ _
  have challenge : (probe p t v).length ≤ t.length + 1 := install_length _ _ _
  have left := run_length p.next pre _ _ before
  have right := run_length (p.choose t).next post _ _ later
  change s.length ≤ _
  omega

end P521.Spec.Security.MuSig.AGM.Shared
