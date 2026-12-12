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
  | .probe m j fields => [query sp.id 98 (label m j) fields]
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

end P521.Spec.Security.MuSig
