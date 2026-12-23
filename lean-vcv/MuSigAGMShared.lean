import MuSigAGMWindow

/-!
Use a single cache through the weight block, intermediate probes,
designated challenge and subsequent probes. Charge dependence only
when the selected transcript matches the roster and challenge cuts.
The complement remains visible in the final game.
-/
namespace P521.Spec.Security.MuSig.AGM.Shared

open OracleComp SchnorrCurve OMDL OMDL.Binding Live.RawChallenge
open Live.RawChallenge.Reservations Bridge
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {q m l tail : Nat} (p : Plan q m l tail)

theorem install_domain {k : Nat} (f : Fin k → Bytes) (u v : Fin k → ChallengeDraw)
    (t : Reads) : (install f u t).map Prod.fst = (install f v t).map Prod.fst := by
  have eq (w : Fin k → ChallengeDraw) :
      (install f w t).map Prod.fst =
        ((List.ofFn f).filter fun x => decide (x ∉ t.map Prod.fst)) ++ t.map Prod.fst := by
    rw [install,List.map_append]
    have gen (xs : Reads) :
        (xs.filter fun p => decide (p.1 ∉ t.map Prod.fst)).map Prod.fst =
          ((xs.map Prod.fst).filter fun x => decide (x ∉ t.map Prod.fst)) := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.filter_cons,List.map_cons]; split <;> simp only [List.map_cons,ih]
    rw [gen,entries,List.map_ofFn]
    rfl
  rw [eq,eq]

def aligned (t : Reads) : Prop :=
  Menu.Consistent (p.choose t).table ∧
    ∀ i, Menu.Available p.first (block p 0) t ((p.choose t).table i)

/-- The uniform comparison and the direct bound on a reduced weight
    cover the same event, so use whichever is smaller. -/
def rosterCost (slots entries keys : Nat) : ℝ≥0∞ :=
  min ((↑(slots*entries) + 1) * (n : ℝ≥0∞)⁻¹ + ↑keys * drawEpsilon)
    ((↑(slots*entries) + 1) * rate)

def price (pre post : Nat) : ℝ≥0∞ :=
  rosterCost q m p.roster.encoded.length +
    (pre * (q * rate) + (↑(q*l) * shortRate + shortRate + post * (q * rate)))

/-- A charge at the last cut uses only first reads after the challenge.
    The starting table for this interval includes the challenge itself. -/
private theorem last_bound (u : Replies p) (t : Reads) (post : Nat)
    (slot : Fin l) (ok : Menu.Consistent (p.choose t).table)
    (indep : ¬ Menu.Dependent (Form.weighted p.roster.keys (Menu.weightsOf u))
      (p.choose t).table)
    (event : Reads → Prop)
    (cover : ∀ v s, Keeps (probe p t v) s → event s →
      Menu.Explained (row p t u v) (Menu.Available (p.choose t).table (probe p t v) s)) :
    Pr{let s ← finish p t post}[event s] ≤
      ↑(q*l) * shortRate + shortRate + post * (q * rate) := by
  let c := p.choose t
  unfold finish
  refine le_trans ?_ (add_le_add (Menu.challenge_menu_bound c.nonce p.roster.keys
    (Menu.weightsOf u) c.offset c.table ok indep) le_rfl)
  refine prEvent_bind_le_prEvent_add_of_support (m := ProbComp) _ _ _ _ ?_
  intro v _ safe
  refine le_trans ?_ (Late.newHit_bound (row p t u v) (probe p t v) c.next post)
  refine prEvent_mono_of_support _ _ _ ?_
  intro s mem win
  by_contra clean
  exact safe (Menu.fill slot (Menu.earlier clean (cover v s (run_keeps _ _ _ _ mem) win)))

/-- The event can inspect the whole final table. Earlier probes are
    unrestricted. Only the table coverage and row implication are used. -/
theorem window_bound (pre post : Nat) (slot : Fin l) (ok : Menu.Consistent p.first)
    (event : Reads → Reads → Prop)
    (tables : ∀ t s, event t s → aligned p t)
    (cover : ∀ u t v s, Keeps (block p u) t → Keeps (probe p t v) s → event t s →
      Menu.Explained (row p t u v) (Menu.Available (p.choose t).table (probe p t v) s)) :
    Pr{let out ← sample p pre post}[event out.1 out.2] ≤ price p pre post := by
  have initial := le_min
    (Menu.weight_menu_bound p.roster.keys p.slot p.honest p.first ok)
    (Menu.reduced_weight_menu_bound p.roster.keys p.slot p.honest p.first ok)
  rw [WeightFork.reducedDraw,prEvent_map] at initial
  unfold sample price
  refine le_trans ?_ (add_le_add initial le_rfl)
  refine prEvent_bind_le_prEvent_add_of_support (m := ProbComp) _ _ _ _ ?_
  intro u _ indep
  let key := Form.weighted p.roster.keys (Menu.weightsOf u)
  refine le_trans ?_ (add_le_add (Late.newHit_bound key (block p u) p.next pre) le_rfl)
  refine prEvent_bind_le_prEvent_add_of_support (m := ProbComp) _ _ _ _ ?_
  intro t mem clean
  simp only [← map_eq_pure_bind,prEvent_map]
  by_cases valid : aligned p t
  · refine last_bound p u t post slot valid.1 ?_ (event t) (fun v s => cover u t v s (run_keeps _ _ _ _ mem))
    rintro ⟨pick,zero⟩
    apply indep
    refine Menu.earlier (table := p.first) clean ⟨_,fun i _ => ?_,zero⟩
    rcases valid.2 (pick i) with old | ⟨x,w,here,miss,eq⟩
    · exact .inl old
    exact .inr ⟨x,w,here,by rw [block,install_domain _ u 0]; exact miss,eq⟩
  have empty : ∀ s, ¬ event t s := fun s h => valid (tables _ _ h)
  simp [empty]

end
end P521.Spec.Security.MuSig.AGM.Shared
