import MuSigAGMGame
import MuSigAGMRank

/-!
The challenge experiment uses one uniform nonzero scalar and two
independent uniform scalars per move. In the comparison experiment
each nonce scalar comes from an independent 66-byte draw. This step
does not replace the secret-address reads in the shared byte game.
-/
namespace P521.Spec.Security.MuSig.AGM.Single

open OracleComp SchnorrCurve Live.RawChallenge.Reservations.Bridge
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {q : Nat}

local instance : SampleableType Scalarˣ := SampleableType.ofFintype _

def keyDraw : ProbComp Forgery.Key :=
  (fun x : Scalarˣ => (⟨x.val,x.ne_zero⟩ : Forgery.Key)) <$> ($ᵗ Scalarˣ)

def pairs (u : WeightFork.Weights (q+q)) : Tape q :=
  fun i => (u (Fin.castAdd q i),u (Fin.natAdd q i))

/-- Packing the independent coordinates into pairs loses no information. -/
theorem pairs_bijective : Function.Bijective (pairs (q := q)) := by
  constructor
  · intro a b eq
    funext i
    refine Fin.addCases (m := q) (n := q) (fun j => ?_) (fun j => ?_) i
    · exact congrArg Prod.fst (congrFun eq j)
    exact congrArg Prod.snd (congrFun eq j)
  intro uv
  refine ⟨Fin.append (Prod.fst ∘ uv) (Prod.snd ∘ uv),?_⟩
  funext i
  simp only [pairs,Fin.append_left,Fin.append_right,Function.comp_apply,Prod.mk.eta]

def experiment (coins : ProbComp (Profile × Strategy q)) (u : WeightFork.Weights (q+q)) :
    ProbComp (Forgery.Key × Tape q × Profile × Strategy q) := do
  let d ← keyDraw
  let player ← coins
  return (d,pairs u,player.1,player.2)

/-- The peer may interleave moves after observing publications and
    choose the submission at the end. The residual term counts only
    successful submissions explainable by the released equations. -/
theorem reduced_game_bound (coins : ProbComp (Profile × Strategy q)) :
    let wide := WeightFork.reducedDraw (q+q) >>= experiment coins
    let ideal := WeightFork.draw (q+q) >>= experiment coins
    Pr{let (d,uv,sp,a) ← wide}[Win sp d uv a] ≤
      Pr{let (d,uv,sp,a) ← ideal}[Solved sp d uv a] +
      Pr{let (d,uv,sp,a) ← ideal}[Win sp d uv a ∧ ¬ fullRank sp d uv a] +
        ↑(2*q) * drawEpsilon := by
  intro wide ideal
  rw [two_mul]
  refine (WeightFork.reduced_bound (experiment coins)
    (fun c => Win c.2.2.1 c.1 c.2.1 c.2.2.2)).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (prEvent_or_le ideal _ _)
  apply prEvent_mono
  rintro ⟨d,uv,sp,a⟩ win
  by_cases rank : fullRank sp d uv a
  · exact Or.inl (solver_correct sp d uv a win rank)
  exact Or.inr ⟨win,rank⟩

end
end P521.Spec.Security.MuSig.AGM.Single
