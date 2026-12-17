import MuSigIndividual

/-!
Track the ordered list in the final submission of one live experiment.
Focusing on a list keeps exactly its share of wins, even when the peer
chooses the list after the last signing request. Programming its weights
changes the experiment, so we account for that change separately.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Replay

open OracleComp OracleSpec SchnorrCurve AggregateFork
open SchnorrRoute (Raw)
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {tail : Nat} {σ : Type}

local instance : UniformAnswerMeasure (Unit →ₒ Scalar) :=
  UniformAnswerMeasure.ofFiniteNonempty _
local instance : SampleableType Scalar := SampleableType.ofFintype _

/-- Keep the submitted list alongside the verifier's decision. -/
def submitted (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ) (count : Nat) :
    ProbComp (List Bytes × Bool) :=
  Prod.fst <$> (simulateQ (Bytes →ₒ Raw tail).romImpl (do
    let (log,mem) ← sessions sp d.val.val a count [] a.initial []
    let out ← a.output log mem
    let ok ← checkOutput tail sp (pack (base d.val.val)) log out
    return (out.ctx.keys,ok))).run ∅

private theorem sessions_focus (sp : Profile) (d : Nat) (a : Opponent tail σ)
    (keys : List Bytes) (count : Nat) (log : Log) (mem : σ) (book : Book) :
    sessions sp d (focus keys a) count log mem book = sessions sp d a count log mem book := by
  induction count generalizing log mem book with
  | zero => rfl
  | succ count ih =>
    rw [sessions,sessions]
    apply bind_congr
    rintro ⟨cmd,next⟩
    apply bind_congr
    rintro ⟨reply,book'⟩
    exact ih _ _ _

theorem accepted_submitted (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count : Nat) :
    accepted sp d a count = Pr{let z ← submitted sp d a count}[z.2 = true] := by
  simp only [accepted,trial,submitted,simulateQ_bind,StateT.run_bind,simulateQ_pure,
    StateT.run_pure,prEvent_map]
  apply prEvent_bind_congr
  rintro ⟨⟨log,mem⟩,cache⟩
  apply prEvent_bind_congr
  rintro ⟨out,cache'⟩
  simp only [prEvent_norm]

theorem accepted_focus (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count : Nat) (keys : List Bytes) :
    accepted sp d (focus keys a) count =
      Pr{let z ← submitted sp d a count}[z.2 = true ∧ z.1 = keys] := by
  rw [accepted,trial,sessions_focus]
  simp only [submitted,focus,bind_map_left,simulateQ_bind,
    StateT.run_bind,simulateQ_pure,StateT.run_pure,prEvent_map]
  apply prEvent_bind_congr
  rintro ⟨⟨log,mem⟩,cache⟩
  apply prEvent_bind_congr
  rintro ⟨out,cache'⟩
  by_cases same : out.ctx.keys = keys
  · simp only [same,ite_true,prEvent_norm,and_true]
  · simp [same,checkOutput,eligible,guard,prEvent_norm]

/-- Count only successful submissions outside the selected family. -/
def outside (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ) (count : Nat)
    (s : Finset (List Bytes)) :=
  Pr{let z ← submitted sp d a count}[z.2 = true ∧ z.1 ∉ s]

theorem accepted_partition (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count : Nat) (s : Finset (List Bytes)) :
    accepted sp d a count =
      (∑ keys ∈ s, accepted sp d (focus keys a) count) + outside sp d a count s := by
  let run := submitted sp d a count
  rw [accepted_submitted,prEvent_eq_prEvent_and_add_prEvent_and_not run _ (fun z => z.1 ∈ s)]
  refine congrArg (· + outside sp d a count s) ?_
  induction s using Finset.induction_on with
  | empty => simp
  | @insert keys s fresh ih =>
    rw [Finset.sum_insert fresh,accepted_focus,← ih,
      prEvent_eq_prEvent_and_add_prEvent_and_not run _ (fun z => z.1 = keys)]
    congr 1
    · apply prEvent_congr
      intro z
      simp only [Finset.mem_insert]
      tauto
    · apply prEvent_congr
      intro z
      by_cases same : z.1 = keys <;> simp [same,fresh]

/-- One list carries at least the average win mass in the covered family.
    This statement uses the same profile and peer for every list. -/
theorem exists_focus (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count : Nat) (s : Finset (List Bytes)) (nonempty : s.Nonempty) :
    ∃ keys ∈ s, (accepted sp d a count - outside sp d a count s) / s.card ≤
      accepted sp d (focus keys a) count := by
  let win := fun keys => accepted sp d (focus keys a) count
  obtain ⟨keys,mem,best⟩ := s.exists_max_image win nonempty
  refine ⟨keys,mem,(ENNReal.div_le_iff (by exact_mod_cast nonempty.card_pos.ne')
    (by finiteness)).mpr (tsub_le_iff_right.mpr ?_)⟩
  rw [accepted_partition sp d a count s]
  refine add_le_add ?_ le_rfl
  exact (Finset.sum_le_sum best).trans (by simp [win,mul_comm])

theorem outside_eq_zero (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count : Nat) (s : Finset (List Bytes))
    (cover : ∀ z ∈ support (submitted sp d a count), z.2 = true → z.1 ∈ s) :
    outside sp d a count s = 0 := by
  exact prEvent_eq_zero_of_forall_mem_support _ _ fun z hz win => win.2 (cover z hz win.1)

/-- Replay the challenge on one of the covered lists in the original
    experiment. No weight programming enters this aggregate bound. -/
theorem marginal_focused_bound (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count q qOut : Nat) (cost : a.bounded sp.id q qOut)
    (s : Finset (List Bytes)) (nonempty : s.Nonempty) :
    let Q := count*(q+1)+qOut
    let ε := (accepted sp d a count - outside sp d a count s) / s.card - ↑(Q+1)*drawEpsilon
    ∃ keys ∈ s, ε * (ε / (Q+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let z ← readLog <$> forks sp d (focus keys a) count q qOut}[
        (z.1-z.2) • generator = weightedKeys sp keys] := by
  intro Q ε
  obtain ⟨keys,mem,h⟩ := exists_focus sp d a count s nonempty
  have le := tsub_le_tsub_right h (↑(Q+1)*drawEpsilon)
  exact ⟨keys,mem,(mul_le_mul' le (tsub_le_tsub_right (ENNReal.div_le_div_right le _) _)).trans
    (focused_bound keys sp d a count q qOut cost)⟩

/-- The one-sided change in focused win probability when independent
    reduced weights replace the profile's weights for this list. -/
def programmingLoss (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count : Nat) (keys : List Bytes) :=
  accepted sp d (focus keys a) count -
    Pr{let b ← WeightFork.reducedDraw keys.length >>=
      attemptAt keys sp d (fun _ => a) count}[b = true]

/-- Choose one list before replay. The bound pays for wins outside the
    family, guessing the list, and the change in its focused win mass.
    There is no general small bound on this last loss for a fixed profile. -/
theorem marginal_individual_bound (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count q qOut : Nat) (cost : a.bounded sp.id q qOut)
    (s : Finset (List Bytes)) (nonempty : s.Nonempty)
    (valid : ∀ keys ∈ s, keys.Nodup ∧ pack (base d.val.val) ∈ keys) :
    let Q := count*(q+1)+qOut
    ∃ keys ∈ s, ∃ j : Fin keys.length, keys[j] = pack (base d.val.val) ∧
      let ε := (accepted sp d a count - outside sp d a count s) / s.card -
        programmingLoss sp d a count keys - ↑keys.length*drawEpsilon - ↑(Q+1)*drawEpsilon
      (ε * (ε / (Q+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹))^2 ≤
        Pr{let x ← WeightFork.solve j (aggregateAt keys sp d (fun _ => a) count q qOut)}[
          x = d.val] + (↑(n-1) : ℝ≥0∞)⁻¹ := by
  intro Q
  obtain ⟨keys,mem,h⟩ := exists_focus sp d a count s nonempty
  obtain ⟨distinct,member⟩ := valid keys mem
  obtain ⟨j,slot⟩ := List.mem_iff_get.mp member
  refine ⟨keys,mem,j,slot,?_⟩
  have cut := tsub_le_tsub_right h (programmingLoss sp d a count keys)
  unfold programmingLoss at cut
  have transfer := cut.trans tsub_tsub_le
  have le := tsub_le_tsub_right (tsub_le_tsub_right transfer (↑keys.length*drawEpsilon))
    (↑(Q+1)*drawEpsilon)
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul' le (tsub_le_tsub_right (ENNReal.div_le_div_right le _) _)) 2).trans
      (reduced_individual_bound keys distinct sp d j slot (fun _ => a) count q qOut
        (fun _ => cost))

end
end P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Replay
