import MuSigAGMShared
import MuSigAGMBindingRows

/-!
Identify the part of a represented win covered by one pair of cuts.
The peer can choose a different final roster or use a previously read
challenge. Such outcomes stay in the game and outside this estimate.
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

theorem get_mem {x : Bytes} {v : ChallengeDraw} {s : Reads} (h : get x s = some v) :
    (x,v) ∈ s := by
  induction s with
  | nil => contradiction
  | cons entry s ih =>
    obtain ⟨y,w⟩ := entry
    rw [get] at h
    split at h
    · rename_i eq
      exact List.mem_cons.mpr (.inl (Prod.ext eq (Option.some.inj h).symm))
    exact List.mem_cons_of_mem _ (ih h)

theorem binding_not_challenge (t s : Reads) (r : BindingRow (profile p.src s)) :
    r.address ≠ (p.choose t).addr p.src.id := by
  intro same
  have eq : "musig/binding" = "schnorr/challenge" :=
    (domain_inj (by decide) (by decide) (by decide) (by decide) same).1
  contradiction

/-- Each issued row must have been read. A binding already present at
    the challenge cut must have its weighted challenge in that table. -/
def Logged (d : Forgery.Key) (uv : Tape q) (a : Single.Strategy q) (t s : Reads) : Prop :=
  ∀ i (r : BindingRow (profile p.src s)),
    BindingRow.Released d.val uv (a.move (pack (base d.val.val))) i r →
    r.address ∈ s.map Prod.fst ∧ (r.address ∈ t.map Prod.fst →
      ∃ j, r.coeff = (p.choose t).table j)

theorem issued_available (d : Forgery.Key) (uv : Tape q) (a : Single.Strategy q)
    (t s : Reads) (v : ChallengeDraw) (logged : Logged p d uv a t s) :
    let h := Single.recorded (profile p.src s) d.val uv (a.move (pack (base d.val.val)))
    ∀ i, i ∉ h.2.2 → Menu.Available (p.choose t).table (probe p t v) s (h.2.1 i) := by
  intro h i used
  obtain ⟨r,issued,eq⟩ := BindingRow.recorded_rows _ _ _ _ i used
  obtain ⟨mem,old⟩ := logged i r issued
  rw [← eq]
  by_cases prior : r.address ∈ t.map Prod.fst
  · exact .inl (old prior)
  obtain ⟨u,hit⟩ := (present _ _).mp mem
  refine .inr ⟨r.address,u,get_mem hit,?_,r.binding_eq (expand _ hit)⟩
  intro inside
  obtain ⟨e,mem',eq'⟩ := List.mem_map.mp inside
  rcases List.mem_append.mp mem' with new | prev
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp new).1
    exact binding_not_challenge p t s r eq'.symm
  exact prior (List.mem_map.mpr ⟨_,prev,eq'⟩)

def Covered (d : Forgery.Key) (uv : Tape q) (a : Single.Strategy q) (t s : Reads) : Prop :=
  let sp := profile p.src s
  let pk := pack (base d.val.val)
  let log := Single.playLog sp d.val uv (a.move pk) q le_rfl [] []
  let sub := a.submit pk log
  Fresh p t ∧ aligned p t ∧ Matches p t sub ∧
    eligible sp pk log sub.out = some (p.choose t).agg ∧ Logged p d uv a t s

theorem explained (d : Forgery.Key) (uv : Tape q) (a : Single.Strategy q)
    (u : Replies p) (t : Reads) (v : ChallengeDraw) (s : Reads)
    (early : Keeps (block p u) t) (late : Keeps (probe p t v) s)
    (ok : Covered p d uv a t s) (loss : ¬ Single.fullRank (profile p.src s) d uv a) :
    Menu.Explained (row p t u v) (Menu.Available (p.choose t).table (probe p t v) s) := by
  obtain ⟨fresh,_,matchSub,valid,logged⟩ := ok
  let pk := pack (base d.val.val)
  let sp := profile p.src s
  have dep := Menu.rank_failure_explained (Single.report sp pk a)
    (Single.recorded sp d.val uv (a.move pk)) _ (issued_available p d uv a t s v logged) loss
  rw [Single.recorded_exact sp d.val d.property,
    report_eq p t s u v pk a _ fresh early late matchSub valid] at dep
  exact dep

/-- The peer here can see the entire cache. The estimate holds even
    for an arbitrary choice of strategy as a function of both tables. -/
theorem covered_bound (pre post : Nat) (slot : Fin l) (ok : Menu.Consistent p.first)
    (d : Forgery.Key) (uv : Tape q) (peer : Reads → Reads → Single.Strategy q) :
    Pr{let (t,s) ← sample p pre post}[
      Covered p d uv (peer t s) t s ∧ ¬ Single.fullRank (profile p.src s) d uv (peer t s)] ≤
        price p pre post := by
  refine window_bound p pre post slot ok
    (fun t s => Covered p d uv (peer t s) t s ∧ ¬ Single.fullRank (profile p.src s) d uv (peer t s))
    (fun _ _ h => h.1.2.1) ?_
  exact fun u t v s early late h => explained p d uv (peer t s) u t v s early late h.1 h.2

end
end P521.Spec.Security.MuSig.AGM.Shared
