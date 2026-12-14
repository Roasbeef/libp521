import MuSigForgery

/-!
The verifier sees only the packed aggregate key. Two different lists
of signers could produce that key. The freshness rules disagree only
when a successful Finish on the other list used the target message.
-/
namespace P521.Spec.Security.MuSig

open OracleComp
open scoped ENNReal

/-- A different ordered list produced the same aggregate key and
    received a share on this message. Count a history only once even
    if several releases witness the collision. -/
def Target.CrossRelease (goal : Target) (sp : Profile) (a : Strategy)
    (history : List Reply) : Prop :=
  ∃ g t, roster sp goal.keys = some g ∧ roster sp t.keys = some t ∧
    g.keys ≠ t.keys ∧ g.pk = t.pk ∧ Released a history t goal.message

/-- The release comes from an actual handle, including when the caller
    first supplied the message at Finish. A rejected attempt cannot
    witness this event. -/
theorem Target.CrossRelease.checked {goal : Target} {sp : Profile} {pk : Bytes}
    {a : Strategy} {history : List Reply}
    (cross : goal.CrossRelease sp a history) (ok : Authorized sp pk a history) :
    ∃ g later past z h pairs u, roster sp goal.keys = some g ∧
      roster sp u.group.keys = some u.group ∧ g.keys ≠ u.group.keys ∧ g.pk = u.group.pk ∧
      history = later ++ .finished z :: past ∧ a past = .finish h goal.message pairs ∧
      Pending a h u past ∧ u.Checked sp pk goal.message pairs z := by
  obtain ⟨g,t,made,built,diff,same,rel⟩ := cross
  obtain ⟨later,past,z,h,pairs,u,hist,cmd,rfl,pending,checked⟩ := rel.checked ok
  exact ⟨g,later,past,z,h,pairs,u,made,built,diff,same,hist,cmd,pending,checked⟩

/-- Only consider targets that already pass ordered freshness. A
    collision alone does not imply an accepting signature. -/
theorem Target.Wins.cross_iff {goal : Target} {sp : Profile} {pk : Bytes}
    {plan : Plan sp} {history : List Reply}
    (win : goal.Wins .ordered sp pk plan.act history)
    (ok : Authorized sp pk plan.act history) :
    goal.CrossRelease sp plan.act history ↔ ¬goal.Wins .aggregate sp pk plan.act history := by
  constructor
  · rintro ⟨g,t,made,_,_,same,rel⟩ ⟨_,u,built,_,fresh⟩
    obtain rfl := Option.some.inj (made.symm.trans built)
    exact fresh t rel same
  · intro fail
    obtain ⟨member,g,made,valid,fresh⟩ := win
    by_contra absent
    apply fail
    refine ⟨member,g,made,valid,fun t rel same => ?_⟩
    obtain ⟨_,_,_,_,_,u,_,_,rfl,pending,_⟩ := rel.checked ok
    exact absent ⟨g,u.group,made,pending.roster plan.built,fresh _ rel,same,rel⟩

namespace Forgery
noncomputable section

/-- Retain the opponent's plan and replies to evaluate both freshness
    rules on one execution. The signing scalar and seed tape are private. -/
structure View (sp : Profile) where
  pk : Bytes
  plan : Plan sp
  history : List Reply

def observe (sp : Profile) (nonce : NonceAlgorithm) (adv : Opponent sp) (steps : Nat) :
    ProbComp (View sp) := do
  let x ← setup sp adv
  let d := x.1.val.val
  (fun history => View.mk (pack (base d)) x.2 history) <$>
    transcript nonce sp d x.2.act steps [] ⟨∅,[],[]⟩

def View.wins {sp : Profile} (v : View sp) (scope : Scope) : Prop :=
  (v.plan.output v.history).Wins scope sp v.pk v.plan.act v.history

def View.cross {sp : Profile} (v : View sp) : Prop :=
  (v.plan.output v.history).CrossRelease sp v.plan.act v.history

theorem observe_authorized {sp : Profile} {nonce : NonceAlgorithm}
    {adv : Opponent sp} {steps : Nat} {v : View sp}
    (game : nonce = run ∨ nonce = fresh) (mem : v ∈ support (observe sp nonce adv steps)) :
    Authorized sp v.pk v.plan.act v.history := by
  obtain ⟨x,_,rest⟩ := mem_support_bind_peel _ _ mem
  obtain ⟨history,reach,rfl⟩ := mem_support_map_peel _ _ rest
  exact transcript_authorized nonce game sp _ _ _ history reach

theorem advantage_eq_observe (sp : Profile) (nonce : NonceAlgorithm) (scope : Scope)
    (adv : Opponent sp) (steps : Nat) :
    advantage sp nonce scope adv steps =
      Pr{let v ← observe sp nonce adv steps}[v.wins scope] := by
  classical
  have eq : setup sp adv >>= trial sp nonce scope steps =
      (fun v : View sp => decide (v.wins scope)) <$> observe sp nonce adv steps := by
    simp only [observe,map_bind,Functor.map_map,View.wins]
    rfl
  simp only [advantage,eq,prEvent_map,decide_eq_true_eq]

/-- This is a partition, with no assumption about the probability of
    finding two rosters with the same key. -/
theorem ordered_split (sp : Profile) (nonce : NonceAlgorithm)
    (game : nonce = run ∨ nonce = fresh) (adv : Opponent sp) (steps : Nat) :
    advantage sp nonce .ordered adv steps = advantage sp nonce .aggregate adv steps +
      Pr{let v ← observe sp nonce adv steps}[v.wins .ordered ∧ v.cross] := by
  rw [advantage_eq_observe,advantage_eq_observe,
    prEvent_eq_prEvent_and_add_prEvent_and_not _ _ (fun v => v.wins .aggregate)]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply prEvent_congr_of_support
    intro v mem
    exact ⟨And.right,fun win => ⟨Target.Wins.ordered win (observe_authorized game mem),win⟩⟩
  · apply prEvent_congr_of_support
    intro v mem
    exact and_congr_right fun win => (Target.Wins.cross_iff win (observe_authorized game mem)).symm

/-- Change the nonce sampler once before splitting. The statistical
    cost therefore occurs once for the entire ordered game. -/
theorem cached_ordered_le (sp : Profile) (adv : Opponent sp) (steps : Nat)
    (fits : ∀ x ∈ support (setup sp adv), ∀ past, Fits x.1.val.val (x.2.act past)) :
    advantage sp run .ordered adv steps ≤ advantage sp fresh .aggregate adv steps +
      Pr{let v ← observe sp fresh adv steps}[v.wins .ordered ∧ v.cross] +
      ((steps * (steps - 1) : Nat) : ℝ≥0∞) / (256^32 : Nat) := by
  rw [← ordered_split sp fresh (Or.inr rfl)]
  exact (ENNReal.absDiff_le_iff.mp (nonce_gap sp .ordered adv steps fits)).1

end
end Forgery
end P521.Spec.Security.MuSig
