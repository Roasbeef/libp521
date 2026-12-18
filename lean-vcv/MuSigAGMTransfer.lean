import MuSigAGMPath

/-!
The left experiment calls Reservations.trial on a sampled stream.
The right experiment samples a scheduled cache. A joint distribution
with these marginals need only preserve the data on the live path.
The theorem charges any failure to do so on a verified submission.
-/
namespace P521.Spec.Security.MuSig.AGM.Transfer

open OracleComp SchnorrCurve Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {q r tail m l : Nat} (b : Probes.Player q r)
    (id : String) (streams : ProbComp (Bytes → Raw tail))

def live : ProbComp Bool := do
  let d ← Single.keyDraw
  let stream ← streams
  let pk := pack (base d.val.val)
  simulateQ (streamHandler stream) (trial (streamProfile id stream) d (Probes.opponent tail pk b) q)

def inputsDraw (q : Nat) : ProbComp (Input tail q) := do
  let d ← Single.keyDraw
  let stream ← streams
  let seeds ← NonceTape.seedDraw q
  return ⟨d,id,stream,seeds⟩

theorem live_eq :
    Pr{let win ← live b id streams}[win = true] =
      Pr{let z ← inputsDraw id streams q}[accepted b z] := by
  unfold live inputsDraw
  apply prEvent_bind_congr
  intro d
  apply prEvent_bind_congr
  intro stream
  rw [(Probes.trial_seed id stream d b).prEvent_eq (· = true),
    ← map_eq_pure_bind,prEvent_map,prEvent_map]
  simp only [NonceTape.play_eq,accepted,logOf,submission,Input.pk,Input.pairs,Input.sp]

abbrev Scheduled (q : Nat) := Shared.World q × (Fin q → Seed)

variable (a : Shared.Schedule q m l tail) (declare : FirstUse.Declare q)

def linked (z : Input tail q) (h : Scheduled q) : Prop :=
  let tp := Shared.privateProfile a b h.1 h.2
  h.1.d = z.d ∧ Agrees b z tp (NonceTape.tape tp z.d h.2)

theorem linked_success (z : Input tail q) (h : Scheduled q) (win : accepted b z)
    (rep : declared b z declare) (agree : linked b a z h) :
    Shared.success a b h.1 h.2 := by
  obtain ⟨same,ok⟩ := agree
  unfold Shared.success
  dsimp only
  rw [NonceTape.win_iff,same]
  exact transfer b z declare _ _ win rep ok

/-- The probability of accepting without a first-use declaration is
    explicit. The verification bit alone does not check this property. -/
def missing :=
  Pr{let z ← inputsDraw id streams q}[accepted b z ∧ ¬ declared b z declare]

def mismatch (joint : ProbComp (Input tail q × Scheduled q)) :=
  Pr{let (z,h) ← joint}[accepted b z ∧ declared b z declare ∧ ¬ linked b a z h]

/-- Restrict the live event to submissions with the required first-use
    declarations. Only discrepancies on such wins contribute here. -/
theorem algebraic_bound (joint : ProbComp (Input tail q × Scheduled q))
    (left : (Prod.fst <$> joint) =ᵈ inputsDraw id streams q)
    (right : (Prod.snd <$> joint) =ᵈ Shared.game a) :
    Pr{let z ← inputsDraw id streams q}[accepted b z ∧ declared b z declare] ≤
      Shared.cost a (Probes.strategy b) + Shared.seedCost a r +
        mismatch b a declare joint := by
  rw [← left.prEvent_eq,prEvent_map]
  refine le_trans ?_ (add_le_add (Shared.shared_bound a b) le_rfl)
  rw [← right.prEvent_eq,prEvent_map]
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono
  rintro ⟨z,h⟩ ⟨win,rep⟩
  by_cases ok : linked b a z h
  · exact Or.inl (linked_success b a declare z h win rep ok)
  exact Or.inr ⟨win,rep,ok⟩

theorem coupled_bound (joint : ProbComp (Input tail q × Scheduled q))
    (left : (Prod.fst <$> joint) =ᵈ inputsDraw id streams q)
    (right : (Prod.snd <$> joint) =ᵈ Shared.game a) :
    Pr{let win ← live b id streams}[win = true] ≤
      Shared.cost a (Probes.strategy b) + Shared.seedCost a r +
        mismatch b a declare joint + missing b id streams declare := by
  rw [live_eq,prEvent_eq_prEvent_and_add_prEvent_and_not _ _ (declared b · declare)]
  exact add_le_add (algebraic_bound b id streams a declare joint left right) le_rfl

end
end P521.Spec.Security.MuSig.AGM.Transfer
