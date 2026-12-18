import MuSigAGMLazyMatch

/-!
Draw the nonce tape and stream independently of the seeds. For each
fixed tape and stream, the reference player determines all its probe
addresses before we draw the seeds. Each address identifies at most
one possible seed across both private labels.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp
open SchnorrRoute (Raw)
open scoped ENNReal
noncomputable section
set_option exponentiation.threshold 2048

variable {q r tail : Nat}

def collision (q : Nat) : ℝ≥0∞ :=
  ↑(q.choose 2) * (↑(256^32 : Nat) : ℝ≥0∞)⁻¹

def probeCost (q r : Nat) : ℝ≥0∞ :=
  ↑(q * ((q+1)*r)) * (↑(256^32 : Nat) : ℝ≥0∞)⁻¹

def independent (q : Nat) (src : ProbComp (Bytes → Raw tail)) :
    ProbComp ((Fin q → Seed) × NonceTape.Draws q × (Bytes → Raw tail)) := do
  let seeds ← NonceTape.seedDraw q
  let u ← Menu.rawWeights (q+q)
  let s ← src
  return (seeds,u,s)

theorem seed_loss (id : String) (d : Forgery.Key) (b : Probes.Player q r)
    (src : ProbComp (Bytes → Raw tail)) :
    Pr{let (seeds,u,s) ← independent q src}[
      ¬ Function.Injective seeds ∨ NonceTape.Hits id d (observed id d u b s) seeds] ≤
      collision q + probeCost q r := by
  rw [independent,(EvalDistEq.bind_bind_swap (NonceTape.seedDraw q) (Menu.rawWeights (q+q)) _).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
  rw [(EvalDistEq.bind_bind_swap (NonceTape.seedDraw q) src _).prEvent_eq]
  refine prEvent_bind_le_of_forall_le _ _ _ fun s => ?_
  rw [← map_eq_pure_bind,prEvent_map]
  refine le_trans (prEvent_or_le _ _ _) (add_le_add (NonceTape.seed_bound q) ?_)
  refine (NonceTape.hits_bound q id d (observed id d u b s)).trans ?_
  exact mul_le_mul_left (Nat.cast_le.mpr (Nat.mul_le_mul_left q (observed_length id d u b s))) _

end
end P521.Spec.Security.MuSig.AGM.Lazy
