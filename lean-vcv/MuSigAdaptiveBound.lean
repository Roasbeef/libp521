import MuSigFreshBound

/-!
A monitored adaptive experiment with a fresh independent seed at each
Begin. Count any fresh transcript address already present in the log,
including honest Begin addresses and public probes. We log both Begin
addresses even when an invalid call would never make them, so this is
a conservative bad event. Signing and probe answers remain adaptive.
-/

namespace P521.Spec.Security.MuSig

open OracleComp OracleSpec
open scoped ENNReal

private def addresses (sp : Profile) (secret : Nat) (cmd : Command) (u : Seed) : List Bytes :=
  match cmd with
  | .begin g i m =>
    let s : Session := ⟨g, i, secret, m, be 32 u.val⟩
    [s.request sp.id .first, s.request sp.id .second]
  | .probe m j fields => [query sp.id 66 (label m j) fields]
  | .finish _ _ _ => []

private def prior (sp : Profile) (secret : Nat) (cmd : Command) (seen : List Bytes)
    (u : Seed) : Bool :=
  match cmd with
  | .begin _ _ _ => (addresses sp secret cmd u).any (· ∈ seen)
  | _ => false

structure Monitored where
  reply : Reply
  state : State
  seen : List Bytes
  bad : Bool

private def flagged (sp : Profile) (secret : Nat) (cmd : Command)
    (st : State) (seen : List Bytes) (u : Seed) : ProbComp Monitored :=
  (fun (r, st') =>
    ⟨r, st', addresses sp secret cmd u ++ seen, prior sp secret cmd seen u⟩) <$>
      step run sp secret cmd {st with seeds := [u]}

/-- The hidden seed is sampled after seeing the entire history. Drawing
    an unused seed on Finish or Probe is immaterial to their behavior. -/
def monitoredStep (sp : Profile) (secret : Nat) (cmd : Command)
    (st : State) (seen : List Bytes) : ProbComp Monitored :=
  ($ᵗ Seed) >>= flagged sp secret cmd st seen

/-- All Begin candidates the strategy can select must be encodable. -/
def Fits (secret : Nat) (cmd : Command) : Prop :=
  match cmd with
  | .begin g i m =>
    ∀ (u : Seed) b, b ∈ (⟨g, i, secret, m, be 32 u.val⟩ : Session).fields → b.size < 2^64
  | _ => True

theorem monitoredStep_bound (sp : Profile) (secret : Nat) (cmd : Command)
    (st : State) (seen : List Bytes) (fits : Fits secret cmd) :
    Pr{let z ← monitoredStep sp secret cmd st seen}[z.bad] ≤
      (seen.length : ℝ≥0∞) / (256^32 : ℕ) := by
  unfold monitoredStep flagged
  have eq : Pr{let z ← ($ᵗ Seed) >>= fun u =>
      (fun (r, st') =>
        (⟨r, st', addresses sp secret cmd u ++ seen, prior sp secret cmd seen u⟩ :
          Monitored)) <$> step run sp secret cmd {st with seeds := [u]}}[z.bad] =
      Pr{let u ← $ᵗ Seed}[prior sp secret cmd seen u] := by
    simp only [map_bind]
    conv_rhs => rw [← bind_pure_comp]
    apply prEvent_bind_congr_of_support
    intro u _
    rw [Functor.map_map, map_eq_bind_pure_comp]
    change prEvent (_ >>= fun _ => pure (prior sp secret cmd seen u = true)) = _
    exact OracleComp.prEvent_bind_const _ _
  rw [eq]
  cases cmd with
  | begin g i m =>
    let s : Session := ⟨g, i, secret, m, #[]⟩
    have h := prior_hit_bound sp.id s seen fits
    simpa only [prior, addresses, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, decide_eq_true_eq, withSeed, s] using h
  | finish | probe =>
    refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).trans_le zero_le
    intro u _ h
    cases h

theorem monitoredStep_length (sp : Profile) (secret : Nat) (cmd : Command)
    (st : State) (seen : List Bytes) (z : Monitored)
    (hz : z ∈ support (monitoredStep sp secret cmd st seen)) :
    z.seen.length ≤ seen.length + 2 := by
  obtain ⟨u, _, hu⟩ := mem_support_bind_peel _ _ hz
  simp only [flagged, support_map, Set.mem_image] at hu
  obtain ⟨⟨_, _⟩, _, rfl⟩ := hu
  cases cmd <;> simp [addresses]

/-- Each step may extend the log by up to two addresses. Return true as
    soon as a step hits the previous log. The strategy continues to see
    only public answers when no hit has occurred. -/
def seenHit (sp : Profile) (secret : Nat) (strategy : Strategy) :
    Nat → List Reply → State → List Bytes → ProbComp Bool
  | 0, _, _, _ => pure false
  | steps+1, history, st, seen => do
    let z ← monitoredStep sp secret (strategy history) st seen
    if z.bad then pure true else
      seenHit sp secret strategy steps (z.reply :: history) z.state z.seen

noncomputable def hitBudget : Nat → Nat → ℝ≥0∞
  | 0, _ => 0
  | steps+1, q => (q : ℝ≥0∞) / (256^32 : ℕ) + hitBudget steps (q + 2)

theorem hitBudget_mono (steps : Nat) : Monotone (hitBudget steps) := by
  induction steps with
  | zero => intro _ _ _; rfl
  | succ steps ih =>
    intro p q h
    simp only [hitBudget]
    gcongr
    exact ih (by omega)

theorem adaptive_hit_bound (sp : Profile) (secret : Nat) (strategy : Strategy)
    (fits : ∀ history, Fits secret (strategy history))
    (steps : Nat) (history : List Reply) (st : State) (seen : List Bytes) :
    Pr{let b ← seenHit sp secret strategy steps history st seen}[b] ≤
      hitBudget steps seen.length := by
  induction steps generalizing history st seen with
  | zero => simp [seenHit, hitBudget]
  | succ steps ih =>
    simp only [seenHit, hitBudget]
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z : Monitored => z.bad) _
      (ε := hitBudget steps (seen.length + 2)) fun z hz notBad => ?_).trans ?_
    · rw [ite_eq_right notBad]
      exact (ih _ _ _).trans (hitBudget_mono steps (monitoredStep_length _ _ _ _ _ _ hz))
    · exact add_le_add (monitoredStep_bound _ _ _ _ _ (fits history)) le_rfl

-- In this game every valid Begin draws two new blocks, even if a
-- previous input would have hit the cache. Store them so that later
-- probes still read the blocks that produced this nonce pair.
def fresh (sp : Profile) (s : Session) (c : Cache) :
    ProbComp (Option Secrets × Cache) := do
  let x ← $ᵗ Draw
  let y ← $ᵗ Draw
  return (sampled s x y, store sp.id s c x y)

private def covers (c : Cache) (seen : List Bytes) :=
  ∀ a, a ∉ seen → c a = none

private theorem fresh_step (sp : Profile) (secret : Nat) (cmd : Command) (u : Seed)
    (st : State) (seen : List Bytes) (log : covers st.cache seen)
    (miss : prior sp secret cmd seen u = false) :
    step run sp secret cmd {st with seeds := [u]} =
      step fresh sp secret cmd {st with seeds := [u]} := by
  cases cmd with
  | begin g i m =>
    simp [prior,addresses] at miss
    simp only [step]
    split
    · rename_i valid
      rw [run_fresh valid (log _ miss.1) (log _ miss.2)]
      rfl
    rfl
  | finish | probe => rfl

private theorem next_log (sp : Profile) (secret : Nat) (cmd : Command) (u : Seed)
    (st : State) (seen : List Bytes) (log : covers st.cache seen)
    (z : Reply × State) (hz : z ∈ support (step fresh sp secret cmd {st with seeds := [u]})) :
    covers z.2.cache (addresses sp secret cmd u ++ seen) := by
  intro a absent
  cases cmd with
  | finish =>
    simp only [step,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact log _ absent
  | probe m j fields =>
    simp [addresses] at absent
    simp only [step,randomOracle.run_eq] at hz
    split at hz
    · simp only [pure_bind,support_pure,Set.mem_singleton_iff] at hz
      subst z
      exact log _ absent.2
    · simp only [bind_assoc,pure_bind,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
      obtain ⟨x,_,rfl⟩ := hz
      simp only [QueryCache.cacheQuery_of_ne _ _ absent.1,log a absent.2]
  | begin g i m =>
    simp [addresses] at absent
    simp only [step] at hz
    split at hz
    · simp only [fresh,bind_assoc,pure_bind,mem_support_bind_iff] at hz
      obtain ⟨x,_,y,_,rest⟩ := hz
      split at rest <;> simp only [support_pure,Set.mem_singleton_iff] at rest <;>
        subst z <;> simp only [store,QueryCache.cacheQuery_of_ne _ _ absent.1,
          QueryCache.cacheQuery_of_ne _ _ absent.2.1,log a absent.2.2]
    · rw [eq_of_mem_support_pure _ hz]
      exact log _ absent.2.2


-- Resample the seed after the strategy chooses a command. Finish
-- and Probe ignore the seed, and only the public replies escape.
def transcript (nonce : NonceAlgorithm) (sp : Profile) (secret : Nat)
    (strategy : Strategy) : Nat → List Reply → State → ProbComp (List Reply)
  | 0, history, _ => pure history
  | steps+1, history, st => do
    let u ← $ᵗ Seed
    let (reply,next) ← step nonce sp secret (strategy history) {st with seeds := [u]}
    transcript nonce sp secret strategy steps (reply :: history) next

private theorem bind_gap {α β : Type} (mx : ProbComp α)
    (f g : α → ProbComp β) (k : α → ProbComp Bool) (win : β → Prop)
    (h : ∀ a ∈ support mx, ENNReal.absDiff Pr{let y ← f a}[win y]
      Pr{let y ← g a}[win y] ≤ Pr{let y ← k a}[y]) :
    ENNReal.absDiff Pr{let y ← mx >>= f}[win y] Pr{let y ← mx >>= g}[win y] ≤
      Pr{let y ← mx >>= k}[y] := by
  rw [ENNReal.absDiff_le_iff]
  exact ⟨prEvent_bind_le_add_of_forall_le_of_support _ _ _ _ _ _ _
    (fun a ha => (ENNReal.absDiff_le_iff.mp (h a ha)).1),
    prEvent_bind_le_add_of_forall_le_of_support _ _ _ _ _ _ _
    (fun a ha => (ENNReal.absDiff_le_iff.mp (h a ha)).2)⟩

private theorem transcript_gap (sp : Profile) (secret : Nat) (strategy : Strategy)
    (win : List Reply → Prop) (steps : Nat) (history : List Reply) (st : State)
    (seen : List Bytes) (log : covers st.cache seen) :
    ENNReal.absDiff Pr{let h ← transcript run sp secret strategy steps history st}[win h]
      Pr{let h ← transcript fresh sp secret strategy steps history st}[win h] ≤
      Pr{let b ← seenHit sp secret strategy steps history st seen}[b] := by
  induction steps generalizing history st seen with
  | zero => simp [transcript,seenHit]
  | succ steps ih =>
    simp only [transcript,seenHit,monitoredStep,bind_assoc]
    apply bind_gap
    intro u _
    simp only [flagged,bind_map_left]
    cases miss : prior sp secret (strategy history) seen u with
    | true =>
      simp [map_bind]
      rw [ENNReal.absDiff_le_iff]
      constructor <;> exact (prEvent_le_one _).trans le_add_self
    | false =>
      simp only [Bool.false_eq_true,ite_false,fresh_step _ _ _ _ _ _ log miss]
      apply bind_gap
      intro z hz
      exact ih _ _ _ (next_log _ _ _ _ _ _ log z hz)


-- The initial list must cover every cached address. The strategy sees
-- the replies but does not see the seeds or the monitored address list.
theorem adaptive_transcript (sp : Profile) (secret : Nat) (strategy : Strategy)
    (fits : ∀ history, Fits secret (strategy history))
    (steps : Nat) (history : List Reply) (st : State) (seen : List Bytes)
    (log : ∀ a, a ∉ seen → st.cache a = none) (win : List Reply → Prop) :
    ENNReal.absDiff Pr{let h ← transcript run sp secret strategy steps history st}[win h]
      Pr{let h ← transcript fresh sp secret strategy steps history st}[win h] ≤
      hitBudget steps seen.length :=
  (transcript_gap sp secret strategy win steps history st seen log).trans
    (adaptive_hit_bound sp secret strategy fits steps history st seen)

theorem empty_transcript (sp : Profile) (secret : Nat) (strategy : Strategy)
    (fits : ∀ history, Fits secret (strategy history))
    (steps : Nat) (win : List Reply → Prop) :
    let initial : State := ⟨∅,[],[]⟩
    ENNReal.absDiff Pr{let h ← transcript run sp secret strategy steps [] initial}[win h]
      Pr{let h ← transcript fresh sp secret strategy steps [] initial}[win h] ≤
      hitBudget steps 0 :=
  adaptive_transcript sp secret strategy fits steps [] ⟨∅,[],[]⟩ [] (by simp) win

end P521.Spec.Security.MuSig
