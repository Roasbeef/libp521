import MuSigAGMLazyObserve
import MuSigAGMLazyBound

/-!
This comparison starts with the online game. No joint distribution
or bound on the number of possible byte addresses is supplied by the
caller. The one-more discrete log experiment still has a rank term.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp SchnorrCurve Live.RawChallenge.Reservations.Bridge
open SchnorrRoute (Raw)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {tail q r : Nat} (b : Probes.Player q r) (id : String)
    (src : ProbComp (Bytes → Raw tail))

/-- The verifier alone never checks algebraic declarations. Keep this
    event separate when moving from the algebraic game to acceptance. -/
def missing (declare : FirstUse.Declare q) :=
  Pr{let z ← inputs id src q}[Transfer.accepted b z ∧ ¬ Transfer.declared b z declare]

def ideal (q : Nat) := WeightFork.draw (q+q) >>= window id src

def solved := Pr{let (d,uv,sp) ← ideal id src q}[
  Single.Solved sp d uv (Probes.strategy b sp)]

def loss (declare : FirstUse.Declare q) (v : Shared.View q) : Prop :=
  earlyWin declare b v.1 v.2.1 v.2.2 ∧
    ¬ Single.fullRank v.2.2 v.1 v.2.1 (Probes.strategy b v.2.2)

def dependent (declare : FirstUse.Declare q) :=
  Pr{let v ← ideal id src q}[loss b declare v]

def cost (declare : FirstUse.Declare q) :=
  solved b id src + dependent b id src declare + ↑(2*q) * drawEpsilon +
    (collision q + probeCost q r)

/-- Keep the declaration rule in the rank term. For a full-rank win
    only the final representations are needed to run the solver. -/
theorem algebraic_bound (declare : FirstUse.Declare q) :
    Pr{let z ← inputs id src q}[Transfer.accepted b z ∧ Transfer.declared b z declare] ≤
      cost b id src declare := by
  have h := reference_bound b id src declare
  rw [supplied_eq] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [two_mul]
  refine (WeightFork.reduced_bound (window id src)
    (fun v => earlyWin declare b v.1 v.2.1 v.2.2)).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (prEvent_or_le (ideal id src q) _ _)
  apply prEvent_mono
  rintro ⟨d,uv,sp⟩ win
  by_cases rank : Single.fullRank sp d uv (Probes.strategy b sp)
  · exact Or.inl (Single.solver_correct _ _ _ _ (earlyWin.win win) rank)
  exact Or.inr ⟨win,rank⟩

theorem online_bound {xs : List Bytes} (ok : Enough b id tail xs)
    (declare : FirstUse.Declare q) :
    Pr{let win ← online b id tail}[win = true] ≤
      cost b id (streams tail xs) declare + missing b id (streams tail xs) declare := by
  rw [(online_overlay b id ok).prEvent_eq,prEvent_map,
    prEvent_eq_prEvent_and_add_prEvent_and_not _ _ (Transfer.declared b · declare)]
  exact add_le_add (algebraic_bound b id _ declare) le_rfl

/-- The same distribution works for every declaration rule. This is
    an existence statement. Enumerating every possible query path can
    cost much more than actually playing the online game. -/
theorem online_reduction (tail : Nat) :
    ∃ src : ProbComp (Bytes → Raw tail),
      (online b id tail =ᵈ Transfer.live b id src) ∧
      (online b id tail =ᵈ verdict b <$> inputs id src q) ∧
      ∀ declare, Pr{let win ← online b id tail}[win = true] ≤
        cost b id src declare + missing b id src declare := by
  obtain ⟨xs,ok⟩ := exists_enough b id tail
  exact ⟨_,online_eq b id ok,online_overlay b id ok,online_bound b id ok⟩

end
end P521.Spec.Security.MuSig.AGM.Lazy
