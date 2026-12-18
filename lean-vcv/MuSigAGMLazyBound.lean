import MuSigAGMLazyCouple
import MuSigAGMLazyLoss
import MuSigAGMLazyDeclare

/-!
On distinct seeds, the joint law of the private draws is exactly
the independent tape law. We can now charge the first private probe
on the independent reference path. The cost counts actual peer
decisions and includes the probes before the final submission.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp Live.RawChallenge
open SchnorrRoute (Raw)
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {tail q r : Nat} (b : Probes.Player q r) (id : String)
    (src : ProbComp (Bytes → Raw tail)) (declare : FirstUse.Declare q)

def supplied (d : Forgery.Key) (u : NonceTape.Draws q) (s : Bytes → Raw tail) :=
  earlyWin declare b d (NonceTape.suppliedTape u) (streamProfile id s)

theorem private_bound (d : Forgery.Key) :
    Pr{let z ← NonceTape.seedDraw q >>= overlay id src d}[
      Transfer.accepted b z ∧ Transfer.declared b z declare] ≤
    Pr{let (seeds,u,s) ← independent q src}[
      supplied b id declare d u s ∨ ¬ Function.Injective seeds ∨
        NonceTape.Hits id d (observed id d u b s) seeds] := by
  unfold independent
  apply prEvent_bind_mono_of_forall_le
  intro seeds
  by_cases inj : Function.Injective seeds
  · rw [← ((prefetch_law tail id d inj).bind_left _).prEvent_eq,bind_map_left]
    unfold overlay prefetched
    apply prEvent_bind_mono_of_forall_le_of_support
    intro v hit
    rw [← map_eq_pure_bind,← map_eq_pure_bind,prEvent_map,prEvent_map]
    apply prEvent_mono
    intro s win
    by_cases clean : NonceTape.Hits id d (observed id d v.1 b s) seeds
    · exact Or.inr (Or.inr clean)
    exact Or.inl (early_match id d seeds b s hit clean declare win.1 win.2)
  · refine le_trans (prEvent_le_one _) (le_of_eq ?_)
    symm
    apply prEvent_eq_one_of_forall_mem_support
    intro x hx
    obtain ⟨u,_,hs⟩ := (mem_support_bind_iff _ _ _).mp hx
    obtain ⟨s,_,last⟩ := (mem_support_bind_iff _ _ _).mp hs
    obtain rfl := eq_of_mem_support_pure _ last
    exact Or.inr (Or.inl inj)

def baseGame (q : Nat) := do
  let d ← Single.keyDraw
  let x ← independent q src
  return (d,x)

theorem reference_bound :
    Pr{let z ← inputs id src q}[Transfer.accepted b z ∧ Transfer.declared b z declare] ≤
      Pr{let (d,_,u,s) ← baseGame src q}[supplied b id declare d u s] +
      (collision q + probeCost q r) := by
  let bad := fun (x : Forgery.Key × (Fin q → Seed) × NonceTape.Draws q × (Bytes → Raw tail)) =>
    ¬ Function.Injective x.2.1 ∨
      NonceTape.Hits id x.1 (observed id x.1 x.2.2.1 b x.2.2.2) x.2.1
  refine le_trans (b := Pr{let (d,seeds,u,s) ← baseGame src q}[
    supplied b id declare d u s ∨ bad (d,seeds,u,s)]) ?_ ?_
  · unfold baseGame inputs
    apply prEvent_bind_mono_of_forall_le
    intro d
    rw [← map_eq_pure_bind,prEvent_map]
    exact private_bound b id src declare d
  refine le_trans (prEvent_or_le _ _ _) (add_le_add le_rfl ?_)
  unfold baseGame
  apply prEvent_bind_le_of_forall_le
  intro d
  rw [← map_eq_pure_bind,prEvent_map]
  exact seed_loss id d b src

def window (u : WeightFork.Weights (q+q)) : ProbComp (Shared.View q) := do
  let d ← Single.keyDraw
  let s ← src
  return (d,Single.pairs u,streamProfile id s)

theorem supplied_eq :
    Pr{let (d,_,u,s) ← baseGame src q}[supplied b id declare d u s] =
    Pr{let (d,uv,sp) ← WeightFork.reducedDraw (q+q) >>= window id src}[
      earlyWin declare b d uv sp] := by
  simp only [baseGame,independent,bind_assoc,pure_bind]
  rw [(EvalDistEq.bind_bind_swap Single.keyDraw (NonceTape.seedDraw q) _).prEvent_eq]
  refine prEvent_bind_eq_of_forall_eq _ (prEvent_true_eq_one _) _ _ fun seeds => ?_
  rw [(EvalDistEq.bind_bind_swap Single.keyDraw (Menu.rawWeights (q+q)) _).prEvent_eq]
  simp only [window,WeightFork.reducedDraw,Menu.rawWeights,bind_map_left]
  apply prEvent_bind_congr
  intro u
  apply prEvent_bind_congr
  intro d
  rw [← map_eq_pure_bind,← map_eq_pure_bind,prEvent_map,prEvent_map]
  rfl

end
end P521.Spec.Security.MuSig.AGM.Lazy
