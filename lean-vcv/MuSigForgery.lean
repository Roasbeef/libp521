import MuSigHistory
import MuSigReplay
import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
The challenger runs one honest signer. An opponent can interleave
sessions and can choose the other keys after seeing the honest key.
Only the ordered keys, message and final signature have to be supplied
at the end. In particular the challenger never asks for the other
signers' shares, nonce pairs or secret keys.
-/
namespace P521.Spec.Security.MuSig

open OracleComp OracleSpec SchnorrCurve
open scoped ENNReal

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

structure Target where
  keys : List Bytes
  message : Bytes
  signature : Bytes

/-- Two rosters can in principle have the same packed aggregate key.
    Keep the two freshness tests separate. -/
inductive Scope where
  | ordered
  | aggregate

def Scope.same (scope : Scope) (g t : Roster) : Prop :=
  match scope with
  | .ordered => g.keys = t.keys
  | .aggregate => g.pk = t.pk

/-- Read the handle just before Finish consumes it. The message here
    comes from Finish even when Begin didn't specify one. -/
def Released (a : Strategy) (history : List Reply) (g : Roster) (m : Bytes) : Prop :=
  ∃ later past z h pairs t, history = later ++ .finished z :: past ∧
    a past = .finish h m pairs ∧ (handles a past)[h]? = some (some t) ∧ t.group = g

/-- In either game each release has a live session, a matching message
    and a checked share for the honest key in that session. -/
theorem Released.checked {sp : Profile} {pk : Bytes} {a : Strategy}
    {history : List Reply} {g : Roster} {m : Bytes}
    (rel : Released a history g m) (ok : Authorized sp pk a history) :
    ∃ later past z h pairs t, history = later ++ .finished z :: past ∧
      a past = .finish h m pairs ∧ t.group = g ∧ Pending a h t past ∧
      t.Checked sp pk m pairs z := by
  obtain ⟨later,past,z,h,pairs,t,rfl,cmd,live,rfl⟩ := rel
  obtain ⟨j,msg,ps,u,finish,slot,pending,checked⟩ := ok.share
  cases Command.finish.inj (cmd.symm.trans finish) with
  | intro eq rest =>
    obtain ⟨rfl,rfl⟩ := rest
    subst j
    obtain rfl := Option.some.inj (Option.some.inj (live.symm.trans slot))
    exact ⟨later,past,z,h,pairs,t,rfl,cmd,rfl,pending,checked⟩

/-- A randomized opponent samples its plan after learning the honest
    packed key. It supplies ordered keys to the draft constructor,
    so it cannot assign arbitrary weights to the honest signer. -/
structure Plan (sp : Profile) where
  act : Strategy
  output : List Reply → Target
  built : ∀ past g i bound, act past = .begin g i bound → roster sp g.keys = some g

def Target.Wins (goal : Target) (scope : Scope) (sp : Profile) (pk : Bytes)
    (a : Strategy) (history : List Reply) : Prop :=
  pk ∈ goal.keys ∧ ∃ g, roster sp goal.keys = some g ∧
    verify sp g.pk goal.message goal.signature = true ∧
    ∀ t, Released a history t goal.message → ¬scope.same g t

private theorem roster_keys {sp : Profile} {keys : List Bytes} {g : Roster}
    (made : roster sp keys = some g) : g.keys = keys ∧ g.pk.size = 66 := by
  unfold roster at made
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp rest
  rw [← Option.some.inj result]
  simp [pack,be]

/-- A share released for these exact keys also counts against the
    aggregate key. No collision assumption is needed in this direction. -/
theorem Target.Wins.ordered {goal : Target} {sp : Profile} {pk : Bytes}
    {plan : Plan sp} {history : List Reply}
    (win : goal.Wins .aggregate sp pk plan.act history)
    (ok : Authorized sp pk plan.act history) :
    goal.Wins .ordered sp pk plan.act history := by
  obtain ⟨member,g,made,valid,fresh⟩ := win
  refine ⟨member,g,made,valid,fun t rel same => ?_⟩
  obtain ⟨_,_,_,_,_,u,_,_,rfl,pending,_⟩ := rel.checked ok
  have built := pending.roster plan.built
  change g.keys = u.group.keys at same
  rw [← same,(roster_keys made).1] at built
  exact fresh _ rel (congrArg Roster.pk (Option.some.inj (made.symm.trans built)))

/-- Even if peers never sent shares to the honest signer, its local
    response already rules out the same request as a fresh forgery. -/
theorem released_not_win {sp : Profile} {g : Roster} {m : Bytes}
    {a : Strategy} {history : List Reply} (made : roster sp g.keys = some g)
    (rel : Released a history g m) (pk sig : Bytes) (scope : Scope) :
    ¬ (Target.mk g.keys m sig).Wins scope sp pk a history := by
  rintro ⟨_,t,built,_,fresh⟩
  obtain rfl := Option.some.inj (made.symm.trans built)
  exact fresh g rel (by cases scope <;> rfl)

/-- A recorded session excludes any candidate signature on the same
    request, including after further commands on other handles. -/
theorem session_not_win (sp : Profile) (g : Roster) (i : Nat) (sk seed : Bytes)
    (bound : Option Bytes) (m pair z : Bytes) (pairs shares : List Bytes) (sig : Bytes)
    (trace : Triple.sessionTrace sp g i sk seed bound m pair z pairs shares sig)
    (a : Strategy) (later past : List Reply) (h : Nat) (next : h = (handles a past).length)
    (beginCmd : a past = .begin g i bound)
    (finishCmd : a (.began h pair :: past) = .finish h m pairs)
    (candidate : Bytes) (scope : Scope) :
    ¬ (Target.mk g.keys m candidate).Wins scope sp (pack (base (num sk))) a
        (later ++ .finished z :: .began h pair :: past) := by
  have made := (Triple.session_exact _ _ _ _ _ _ _ _ _ _ _ _ trace).1
  apply released_not_win made
  refine ⟨later,.began h pair :: past,z,h,pairs,⟨g,i,bound,pair⟩,rfl,finishCmd,?_,rfl⟩
  rw [handles,beginCmd,updateHandles,next,List.getElem?_append_right (le_refl _),Nat.sub_self]
  rfl

/-- The target must parse as a canonical Schnorr signature under the
    recomputed aggregate key. No individual shares enter this equation. -/
theorem Target.Wins.equation {goal : Target} {sp : Profile} {pk : Bytes}
    {a : Strategy} {history : List Reply} {scope : Scope}
    (win : goal.Wins scope sp pk a history) :
    ∃ (g : Roster) (key nonce : PackedPoint) (s : Scalar), roster sp goal.keys = some g ∧
      key.val = g.pk ∧ goal.signature = nonce.val ++ be 66 s.val ∧
      s • generator = point nonce + challenge sp g.pk goal.message nonce.val • point key := by
  obtain ⟨_,g,made,valid,_⟩ := win
  have size : goal.signature.size = 132 := by
    by_contra h
    simp [verify, Spec.equation, guard, h] at valid
  let r := goal.signature.extract 0 66
  let z := goal.signature.extract 66 132
  have split : goal.signature = r ++ z := by
    dsimp only [r,z]
    rw [Array.extract_append_extract]
    exact (Array.extract_eq_self_of_le (ge_of_eq size.symm)).symm
  rw [split] at valid
  obtain ⟨key,nonce,s,hk,hr,hs,eq⟩ := (verify_parsed sp g.pk goal.message r z
    (roster_keys made).2 (by simp [r,size]) (by simp [z,size])).mp valid
  exact ⟨g,key,nonce,s,made,hk,by rw [split,hr,hs],by rw [hr]; exact eq⟩

namespace Forgery

noncomputable section

abbrev Key := {d : Scalar // d ≠ 0}

local instance : Nonempty Key := ⟨⟨1,one_ne_zero⟩⟩
local instance : SampleableType Key := SampleableType.ofFintype _

abbrev Opponent (sp : Profile) := Bytes → ProbComp (Plan sp)

/-- Keep the key and opponent coins identical across games. -/
def setup (sp : Profile) (adv : Opponent sp) : ProbComp (Key × Plan sp) := do
  let d ← $ᵗ Key
  let plan ← adv (pack (base d.val.val))
  return (d,plan)

open scoped Classical in
def trial (sp : Profile) (nonce : NonceAlgorithm) (scope : Scope) (steps : Nat)
    (x : Key × Plan sp) : ProbComp Bool :=
  let d := x.1.val.val
  let plan := x.2
  (fun history => decide ((plan.output history).Wins scope sp (pack (base d)) plan.act history)) <$>
    transcript nonce sp d plan.act steps [] ⟨∅,[],[]⟩

def advantage (sp : Profile) (nonce : NonceAlgorithm) (scope : Scope)
    (adv : Opponent sp) (steps : Nat) : ℝ≥0∞ :=
  Pr{let win ← setup sp adv >>= trial sp nonce scope steps}[win = true]

theorem aggregate_le_ordered (sp : Profile) (nonce : NonceAlgorithm)
    (game : nonce = run ∨ nonce = fresh) (adv : Opponent sp) (steps : Nat) :
    advantage sp nonce .aggregate adv steps ≤ advantage sp nonce .ordered adv steps := by
  unfold advantage
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨d,plan⟩
  simp only [trial,prEvent_map,decide_eq_true_eq]
  apply prEvent_mono_of_support
  intro history mem win
  exact Target.Wins.ordered win (transcript_authorized nonce game sp _ _ _ history mem)

-- Apply the same constant loss after sampling the key and the
-- opponent's plan. There is no failure event in this common prefix.
private theorem average {α : Type} (draw : ProbComp α) (f g : α → ProbComp Bool)
    (loss : ℝ≥0∞) (gap : ∀ x ∈ support draw,
      ENNReal.absDiff Pr{let p ← f x}[p = true] Pr{let p ← g x}[p = true] ≤ loss) :
    ENNReal.absDiff Pr{let p ← draw >>= f}[p = true] Pr{let p ← draw >>= g}[p = true] ≤ loss := by
  have zero : Pr{let _ ← draw}[False] ≤ 0 := by simp
  rw [ENNReal.absDiff_le_iff]
  constructor
  · simpa only [add_zero] using prEvent_bind_le_add_of_disagree
      (my := f) (oc := g) (q := fun b => b = true) (ε₂ := loss) zero
      (fun x hx _ => (ENNReal.absDiff_le_iff.mp (gap x hx)).1)
  · simpa only [add_zero] using prEvent_bind_le_add_of_disagree
      (my := g) (oc := f) (q := fun b => b = true) (ε₂ := loss) zero
      (fun x hx _ => (ENNReal.absDiff_le_iff.mp (gap x hx)).2)

/-- Only nonce sampling changes. The adversary keeps its signing
    interface and its ability to probe the nonce cache in both games. -/
theorem nonce_gap (sp : Profile) (scope : Scope) (adv : Opponent sp) (steps : Nat)
    (fits : ∀ x ∈ support (setup sp adv), ∀ past, Fits x.1.val.val (x.2.act past)) :
    ENNReal.absDiff (advantage sp run scope adv steps) (advantage sp fresh scope adv steps) ≤
      ((steps * (steps - 1) : Nat) : ℝ≥0∞) / (256^32 : Nat) := by
  have cost := hitBudget_closed steps 0
  rw [Nat.mul_zero,Nat.zero_add] at cost
  rw [← cost]
  apply average
  intro x hx
  simp only [trial,prEvent_map,decide_eq_true_eq]
  exact empty_transcript sp x.1.val.val x.2.act (fits x hx) steps _

end
end Forgery
end P521.Spec.Security.MuSig
