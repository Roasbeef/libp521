import SchnorrEnd

/-!
Count the local work in the transcript adapter used by wire_euf_cma.
The overlap test enumerates pairs from two logs even on cache hits.
This cost does not appear in a bound on the number of oracle queries.
-/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrCurve SchnorrRoute
noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

private def lengths {tail : Nat} (s : State tail) :=
  (s.auxLog.length,s.rawLog.length,s.seen.length)

private theorem fill_lengths (id : String) (pk : PackedPoint) (tail : Nat)
    (a : Bytes) (s : State tail) (z : Raw tail × State tail)
    (hz : z ∈ support ((fillRaw id pk tail a).run s)) :
    lengths z.2 = lengths s := by
  simp only [fillRaw,StateT.run] at hz
  split at hz
  · rw [eq_of_mem_support_pure _ hz]
  · obtain ⟨_,_,hx⟩ := mem_support_bind_peel _ _ hz
    rw [eq_of_mem_support_pure _ hx]
    rfl

private theorem step_lengths (id : String) (pk : PackedPoint) (tail : Nat)
    (q : (Wire tail).Domain) (s : State tail)
    (z : (Wire tail).Range q × State tail)
    (hz : z ∈ support (((eagerImpl id pk tail) q).run s)) :
    lengths z.2 = (s.auxLog.length + (if charge true q then 1 else 0),
      s.rawLog.length + (if charge false q then 1 else 0),
      s.seen.length + (if charge true q then 1 else 0)) := by
  rcases q with ((i | ⟨x,w⟩) | ask)
  · change z ∈ support ((HasQuery.query (spec := TypedWorld) (.inl (.inl i)) :
        OracleComp TypedWorld (Fin (i+1))) >>= fun u => pure (u,s)) at hz
    obtain ⟨_,_,last⟩ := mem_support_bind_peel _ _ hz
    rw [eq_of_mem_support_pure _ last]
    rfl
  · simp only [eagerImpl,impl,runRaw,StateT.run] at hz
    obtain ⟨y,hy,rest⟩ := mem_support_bind_peel _ _ hz
    rw [eq_of_mem_support_pure _ rest]
    have h := fill_lengths id pk tail x s y hy
    simp only [lengths,Prod.mk.injEq] at h
    simp [lengths,charge,h.1,h.2.1,h.2.2]
  · simp only [eagerImpl,runSignEager,StateT.run] at hz
    obtain ⟨⟨mask,st⟩,aux,rest⟩ := mem_support_bind_peel _ _ hz
    change (mask,st) ∈ support ((readAux id pk tail ask.1).run s) at aux
    rw [readAux,StateT.run_map,support_map] at aux
    obtain ⟨y,hy,eq⟩ := aux
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have h := fill_lengths id pk tail _ s y hy
    simp only [lengths,Prod.mk.injEq] at h
    dsimp only at rest
    split at rest
    · rw [eq_of_mem_support_pure _ rest]
      simp [lengths,recordSign,charge,h.1,h.2.1,h.2.2]
    · obtain ⟨_,_,r⟩ := mem_support_bind_peel _ _ rest
      obtain ⟨u,hu,done⟩ := mem_support_bind_peel _ _ r
      rw [eq_of_mem_support_pure _ done]
      exact (fill_lengths id pk tail _ _ u hu).trans (by
        simp [lengths,recordSign,charge,h.1,h.2.1,h.2.2])

-- The handler logs a signing request even when it returns a cached
-- reply. A local coin draw adds no entry to either list.
theorem log_budget (id : String) (pk : PackedPoint) (tail : Nat)
    {α : Type} (p : OracleComp (Wire tail) α) (s : State tail) (qS qH : Nat)
    (hS : p.IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : p.IsQueryBoundP (fun t => charge false t = true) qH)
    (z : α × State tail) (hz : z ∈ support ((simulateQ (eagerImpl id pk tail) p).run s)) :
    z.2.auxLog.length ≤ s.auxLog.length + qS ∧
    z.2.rawLog.length ≤ s.rawLog.length + qH ∧
    z.2.seen.length ≤ s.seen.length + qS := by
  induction p using OracleComp.inductionOn generalizing qS qH s with
  | pure x =>
    rw [simulateQ_pure,StateT.run_pure] at hz
    rw [eq_of_mem_support_pure _ hz]
    simp
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hS hH
    rw [simulateQ_query_bind,StateT.run_bind] at hz
    obtain ⟨u,hu,rest⟩ := mem_support_bind_peel _ _ hz
    have bound := ih u.1 u.2 _ _ (hS.2 u.1) (hH.2 u.1) rest
    have step := step_lengths id pk tail q s u hu
    simp only [lengths,Prod.mk.injEq] at step
    have hs := hS.1
    have hh := hH.1
    rcases q with ((i | x) | t) <;> simp [charge] at hs hh step bound <;> omega

theorem candidates_length (id : String) (aux : List (Aux × Bytes)) (probes : List Bytes) :
    (maskCandidates id aux probes).length = aux.length * probes.length := by
  induction aux with
  | nil => simp [maskCandidates]
  | cons a xs ih =>
    unfold maskCandidates at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih]
    rw [Nat.add_mul,one_mul,Nat.add_comm]

/-- At most one list of qS*qH candidates is passed to find? per
    invocation of the augmented adversary. Each candidate test is a
    scalar multiplication by G and a point comparison. -/
theorem scan_bound (id : String) (pk : PackedPoint) (tail : Nat)
    (a : WireAdversary tail) (qS qH : Nat)
    (hS : (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : (a pk).IsQueryBoundP (fun t => charge false t = true) qH)
    (z : (Msg × Bytes) × State tail)
    (hz : z ∈ support ((simulateQ (eagerImpl id pk tail) (a pk)).run (State.empty tail))) :
    (maskCandidates id z.2.auxLog z.2.rawLog).length ≤ qS * qH ∧
      z.2.seen.length ≤ qS := by
  have h := log_budget id pk tail _ _ _ _ hS hH z hz
  simp only [State.empty,List.length_nil,zero_add] at h
  rw [candidates_length]
  exact ⟨Nat.mul_le_mul h.1 h.2.1,h.2.2⟩

end
end P521.Spec.SchnorrAdapter
