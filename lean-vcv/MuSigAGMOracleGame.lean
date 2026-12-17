import MuSigAGMProbes
import MuSigAGMSeedGame

/-!
In the reservation game the peer can probe raw bytes between any two
moves, and again before submission. Compare only the queries the peer
makes along the independent reference run. Up to the first difference
the same log and raw replies force the same next decision.
-/
namespace P521.Spec.Security.MuSig.AGM.Shared

open OracleComp SchnorrCurve OMDL OMDL.Binding Live.RawChallenge.Reservations Bridge
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {q m l tail r : Nat} (a : Schedule q m l tail) (b : Probes.Player q r)

def pastLog (w : World q) : Log :=
  let sp := publicProfile a w.history
  let pk := pack (base w.d.val.val)
  Single.playLog sp w.d.val (NonceTape.suppliedTape w.draws)
    ((Probes.strategy b sp).move pk) q le_rfl [] []

def probes (w : World q) :=
  Probes.queries b (publicProfile a w.history) (pack (base w.d.val.val)) (pastLog a b w)

/-- Only addresses matter for this event. We pad the unused value
    field when appending the peer's query addresses to the cache. -/
def observed (w : World q) : Reads :=
  w.tables.2 ++ (probes a b w).map (fun x => (x,0))

theorem observed_length (w : World q) (mem : w ∈ support (world a)) :
    (observed a b w).length ≤ capacity a + (q+1)*r := by
  rw [observed,List.length_append,List.length_map]
  refine Nat.add_le_add (capacity_bound a w mem) ?_
  have h := Probes.count b (publicProfile a w.history) (pack (base w.d.val.val)) (pastLog a b w)
  rw [pastLog,length_play,List.length_nil,Nat.add_zero] at h
  exact h

def privateProfile (w : World q) (seeds : Fin q → Seed) :=
  complete (link a w (Probes.strategy b)) w.tables.2 seeds

def safe (w : World q) (seeds : Fin q → Seed) : Prop :=
  Function.Injective seeds ∧
    ¬ NonceTape.Hits (publicProfile a w.history).id w.d (observed a b w) seeds

/-- The real peer can decide after each reply. Agreement along the
    reference history suffices, including the last submission probes. -/
theorem match_path (w : World q) (seeds : Fin q → Seed) (ok : safe a b w seeds) :
    let tp := privateProfile a b w seeds
    NonceTape.Matched (link a w (Probes.strategy b)) ⟨tp,seeds,Probes.strategy b tp⟩ := by
  intro tp
  let sp := publicProfile a w.history
  let pk := pack (base w.d.val.val)
  let ref := link a w (Probes.strategy b)
  have reply : NonceTape.Replies tp w.d seeds w.draws :=
    private_replies ref _ _ ok.1 fun ⟨i,c,mem⟩ =>
      ok.2 ⟨i,c,by rw [observed,List.map_append]; exact List.mem_append_left _ mem⟩
  have pub : NonceTape.PublicReads tp sp :=
    NonceTape.public_of_private w.d seeds rfl fun x width away =>
      untouched ref _ _ x away width
  have forward : NonceTape.PublicReads sp tp :=
    ⟨fun xs => (pub.digest xs).symm,fun xs => (pub.weight xs).symm,
      fun xs => (pub.binding xs).symm,fun xs => (pub.challenge xs).symm⟩
  have agree : NonceTape.SamePeer pk (Probes.strategy b tp) (Probes.strategy b sp)
      (pastLog a b w) := by
    apply Probes.stable
    intro x mem width
    refine (untouched ref w.tables.2 seeds x ?_ width).symm
    rintro i c eq
    apply ok.2
    refine ⟨i,c,?_⟩
    rw [observed,List.map_append]
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨(x,0),List.mem_map.mpr ⟨x,mem,rfl⟩,eq⟩)
  have same := forward.play_eq w.d (NonceTape.suppliedTape w.draws)
    ((Probes.strategy b sp).move pk) ((Probes.strategy b tp).move pk)
    q le_rfl [] [] (fun _ _ h => (agree.1 _ _ h).symm)
  refine ⟨reply,pub,?_⟩
  change NonceTape.SamePeer pk (Probes.strategy b tp) (Probes.strategy b sp)
    (NonceTape.play tp w.d seeds ((Probes.strategy b tp).move pk) q le_rfl [] [])
  rw [NonceTape.play_eq,reply.tape_eq,← same]
  exact agree

def seedCost (a : Schedule q m l tail) (r : Nat) : ℝ≥0∞ :=
  ↑(q.choose 2) * (↑(256^32 : Nat) : ℝ≥0∞)⁻¹ +
    ↑(q * (capacity a + (q+1)*r)) * (↑(256^32 : Nat) : ℝ≥0∞)⁻¹

theorem unsafe_bound (w : World q) (mem : w ∈ support (world a)) :
    Pr{let seeds ← NonceTape.seedDraw q}[¬ safe a b w seeds] ≤ seedCost a r := by
  refine le_trans ?_ (add_le_add (NonceTape.seed_bound q)
    ((NonceTape.hits_bound q (publicProfile a w.history).id w.d (observed a b w)).trans
      (mul_le_mul_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (observed_length a b w mem))) _)))
  refine le_trans ?_ (prEvent_or_le _ _ _)
  exact prEvent_mono _ _ _ fun _ bad => or_iff_not_imp_left.mpr fun inj =>
    of_not_not fun clean => bad ⟨of_not_not inj,clean⟩

def game : ProbComp (World q × (Fin q → Seed)) := do
  let w ← world a
  let seeds ← NonceTape.seedDraw q
  return (w,seeds)

def success (w : World q) (seeds : Fin q → Seed) : Prop :=
  let sp := privateProfile a b w seeds
  NonceTape.Win sp w.d seeds (Probes.strategy b sp)

/-- Keep all wins, including those where a designated address was
    already present. Only covered dependence is paid by the rank bound. -/
theorem shared_reference :
    Pr{let (w,seeds) ← game a}[success a b w seeds] ≤
      Pr{let w ← world a}[won a (Probes.strategy b) w.history] + seedCost a r := by
  unfold game
  refine prEvent_bind_le_prEvent_add_of_support (m := ProbComp) _ _ _ _ ?_
  intro w mem miss
  rw [← map_eq_pure_bind,prEvent_map]
  refine le_trans ?_ (unsafe_bound a b w mem)
  apply prEvent_mono
  exact fun seeds win ok => miss ((match_path a b w seeds ok).win win)

theorem shared_bound :
    Pr{let (w,seeds) ← game a}[success a b w seeds] ≤
      cost a (Probes.strategy b) + seedCost a r :=
  (shared_reference a b).trans (add_le_add (reference_bound a (Probes.strategy b)) le_rfl)

end
end P521.Spec.Security.MuSig.AGM.Shared
