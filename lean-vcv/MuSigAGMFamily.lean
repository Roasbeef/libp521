import MuSigAGMDeclared

/-!
Selecting the final target can depend on the whole run. Compare a
finite family of schedules only when they agree in distribution on
the key, pair tape and completed profile. The intermediate cache
states need not have the same distribution.
-/
namespace P521.Spec.Security.MuSig.AGM.Shared

open OracleComp SchnorrCurve Live.RawChallenge.Reservations.Bridge
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

variable {q m l tail r : Nat} {ι : Type} [Fintype ι]

abbrev View (q : Nat) := Forgery.Key × Tape q × Profile

def view (a : Schedule q m l tail) (h : History q) : View q :=
  (h.1,h.2.1,publicProfile a h)

def loss (peer : Profile → Single.Strategy q) (v : View q) : Prop :=
  let (d,uv,sp) := v
  Single.Win sp d uv (peer sp) ∧ ¬ Single.fullRank sp d uv (peer sp)

/-- A choice is an analysis of the completed experiment. The public
    solver never calls it and need not know the scalar inputs. -/
theorem selection_bound (a : Schedule q m l tail) (peer : Profile → Single.Strategy q)
    (other : ι → Schedule q m l tail) (pick : View q → ι)
    (same : ∀ i, (view a <$> ideal a) =ᵈ (view (other i) <$> ideal (other i))) :
    Pr{let h ← ideal a}[loss peer (view a h)] ≤
      ∑ i, (Pr{let h ← ideal (other i)}[
        pick (view (other i) h) = i ∧ outside (other i) peer h] + budget (other i)) := by
  let slice := fun i (v : View q) => pick v = i ∧ loss peer v
  have transfer (i) := (same i).prEvent_eq (slice i)
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
    (f := fun i => Pr{let h ← ideal a}[slice i (view a h)]) ?_)
  · refine le_trans ?_ (prEvent_exists_le (ideal a) (fun i h => slice i (view a h)))
    exact prEvent_mono _ _ _ fun h win => ⟨pick (view a h),rfl,win⟩
  intro i _
  have eq := transfer i
  rw [prEvent_map,prEvent_map] at eq
  rw [eq]
  let b := other i
  refine le_trans (prEvent_le_prEvent_add_prEvent_of_imp _
    (r := fun h => covered b peer h ∧ ¬ rank b peer h) ?_) (add_le_add le_rfl ?_)
  · rintro h ⟨chosen,win,dep⟩ no
    exact ⟨chosen,win,dep,fun valid => no ⟨valid,dep⟩⟩
  exact inside_bound b peer

/-- The cost of changing the schedule is paid only on the rank term.
    A missing or inconsistent row is charged in its selected slice. -/
theorem family_bound (a : Schedule q m l tail) (b : Probes.Player q r)
    (declare : FirstUse.Declare q) (other : ι → Schedule q m l tail) (pick : View q → ι)
    (same : ∀ i, (view a <$> ideal a) =ᵈ (view (other i) <$> ideal (other i))) :
    let peer := Probes.strategy b
    Pr{let (w,seeds) ← game a}[declaredWin a b declare w seeds] ≤
      Pr{let h ← ideal a}[solved a peer h] +
        (∑ i, (Pr{let h ← ideal (other i)}[
          pick (view (other i) h) = i ∧ outside (other i) peer h] + budget (other i))) +
        ↑(2*q) * drawEpsilon + seedCost a r := by
  intro peer
  have base := reference_cost a peer
  rw [← world_map,prEvent_map] at base
  refine le_trans ?_ ((shared_reference a b).trans (add_le_add (base.trans ?_) le_rfl))
  · exact prEvent_mono _ _ _ fun h => declared_success a b declare h.1 h.2
  exact add_le_add (add_le_add le_rfl (selection_bound a peer other pick same)) le_rfl

end
end P521.Spec.Security.MuSig.AGM.Shared
