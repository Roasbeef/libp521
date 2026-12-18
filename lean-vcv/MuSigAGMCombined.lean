import MuSigAGMLive
import MuSigAGMNonceDraw

/-!
The roster may depend on public points, including the honest public
key. Sample the cache conditional on those points. A solver can run
the same selection on the public input of the one-more challenger.
-/
namespace P521.Spec.Security.MuSig.AGM.Shared

open OracleComp SchnorrCurve OMDL OMDL.Binding Live.RawChallenge.Reservations.Bridge
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {q m l tail : Nat}

structure Schedule (q m l tail : Nat) where
  select : Point → (Fin q → Point × Point) → Plan q m l tail
  pre : Nat
  post : Nat
  slot : Fin l
  maxKeys : Nat
  initial : Nat
  size : ∀ X pairs, (select X pairs).roster.encoded.length ≤ maxKeys
  prior : ∀ X pairs, (select X pairs).past.length ≤ initial
  consistent : ∀ X pairs, Menu.Consistent (select X pairs).first

variable (a : Schedule q m l tail) (peer : Profile → Single.Strategy q)

def plan (d : Forgery.Key) (uv : Tape q) : Plan q m l tail :=
  a.select (d.val • generator) (publish ∘ uv)

def budget : ℝ≥0∞ :=
  ((↑(q*m) + 1) * (n : ℝ≥0∞)⁻¹ + ↑a.maxKeys * drawEpsilon) +
    (a.pre * (q * rate) + (↑(q*l) * shortRate + shortRate + a.post * (q * rate)))

theorem price_le (d : Forgery.Key) (uv : Tape q) :
    price (plan a d uv) a.pre a.post ≤ budget a := by
  unfold price budget
  exact add_le_add (add_le_add le_rfl (mul_le_mul_left
    (Nat.cast_le.mpr (a.size _ _)) _)) le_rfl

abbrev History (q : Nat) := Forgery.Key × Tape q × Reads × Reads

def window (u : WeightFork.Weights (q+q)) : ProbComp (History q) := do
  let d ← Single.keyDraw
  let uv := Single.pairs u
  let z ← sample (plan a d uv) a.pre a.post
  return (d,uv,z)

def ideal := WeightFork.draw (q+q) >>= window a

def publicProfile (h : History q) : Profile :=
  profile (plan a h.1 h.2.1).src h.2.2.2

def won (h : History q) : Prop :=
  let sp := publicProfile a h
  Single.Win sp h.1 h.2.1 (peer sp)

def rank (h : History q) : Prop :=
  let sp := publicProfile a h
  Single.fullRank sp h.1 h.2.1 (peer sp)

def covered (h : History q) : Prop :=
  Covered (plan a h.1 h.2.1) h.1 h.2.1 (peer (publicProfile a h)) h.2.2.1 h.2.2.2

def outside (h : History q) := won a peer h ∧ ¬ rank a peer h ∧ ¬ covered a peer h

def solved (h : History q) : Prop :=
  let sp := publicProfile a h
  Single.Solved sp h.1 h.2.1 (peer sp)

def cost : ℝ≥0∞ :=
  Pr{let h ← ideal a}[solved a peer h] +
    (Pr{let h ← ideal a}[outside a peer h] + budget a) + ↑(2*q) * drawEpsilon

/-- A solver chooses its schedule from public points, samples the
    public table and then runs the bounded single-history solver. -/
theorem inside_bound :
    Pr{let h ← ideal a}[covered a peer h ∧ ¬ rank a peer h] ≤ budget a := by
  unfold ideal
  refine prEvent_bind_le_of_forall_le _ _ _ fun u => ?_
  unfold window
  refine prEvent_bind_le_of_forall_le _ _ _ fun d => ?_
  rw [← map_eq_pure_bind,prEvent_map]
  let p := plan a d (Single.pairs u)
  exact (covered_bound p a.pre a.post a.slot (a.consistent _ _) d (Single.pairs u)
    (fun _ s => peer (profile p.src s))).trans (price_le a d _)

theorem rank_bound :
    Pr{let h ← ideal a}[won a peer h ∧ ¬ rank a peer h] ≤
      Pr{let h ← ideal a}[outside a peer h] + budget a := by
  refine le_trans (prEvent_le_prEvent_add_prEvent_of_imp _
    (r := fun h => covered a peer h ∧ ¬ rank a peer h) ?_) (add_le_add le_rfl (inside_bound a peer))
  · exact fun h win no => ⟨win.1,win.2,fun cover => no ⟨cover,win.2⟩⟩

theorem reference_cost :
    Pr{let h ← WeightFork.reducedDraw (q+q) >>= window a}[won a peer h] ≤
      Pr{let h ← ideal a}[solved a peer h] +
      Pr{let h ← ideal a}[won a peer h ∧ ¬ rank a peer h] + ↑(2*q) * drawEpsilon := by
  rw [two_mul]
  refine (WeightFork.reduced_bound (window a) (won a peer)).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono
  intro h win
  by_cases good : rank a peer h
  · exact Or.inl (Single.solver_correct _ _ _ _ win good)
  exact Or.inr ⟨win,good⟩

theorem reduced_bound :
    Pr{let h ← WeightFork.reducedDraw (q+q) >>= window a}[won a peer h] ≤ cost a peer :=
  (reference_cost a peer).trans (add_le_add (add_le_add le_rfl (rank_bound a peer)) le_rfl)

end
end P521.Spec.Security.MuSig.AGM.Shared
