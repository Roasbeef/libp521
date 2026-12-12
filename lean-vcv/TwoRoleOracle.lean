import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
Compare sharing one random-oracle answer table with sampling separate
tables for two roles. Address equality, not extraction length, defines
a cross-role hit. Instantiate the answer with an entire bounded XOF
block to preserve the prefix law under arbitrary probe widths.
-/

namespace P521.TwoRoleOracle

open OracleComp OracleSpec
open scoped ENNReal

abbrev Roles (D R : Type) := (Bool × D) →ₒ R
abbrev Cache (D R : Type) := (D →ₒ R).QueryCache

variable {D R : Type}

structure Tables (D R : Type) where
  priv : Cache D R
  pub : Cache D R
  overlap : Bool

def Tables.empty : Tables D R := ⟨∅, ∅, false⟩
def Tables.side (c : Tables D R) (privateSide : Bool) := if privateSide then c.priv else c.pub
def Tables.shared (c : Tables D R) : Cache D R := ⟨fun a => (c.priv a).or (c.pub a)⟩

variable [DecidableEq D]

def Tables.record (c : Tables D R) (q : Bool × D) (r : R) : Tables D R :=
  let seen := (c.side (!q.1) q.2).isSome
  if q.1 then ⟨c.priv.cacheQuery q.2 r, c.pub, c.overlap || seen⟩
  else ⟨c.priv, c.pub.cacheQuery q.2 r, c.overlap || seen⟩

def Tables.intersection (c : Tables D R) : Prop :=
  ∃ a, c.priv a ≠ none ∧ c.pub a ≠ none

theorem Tables.record_intersection (c : Tables D R) (q : Bool × D) (r : R) :
    (c.record q r).intersection ↔
      c.intersection ∨ (c.side (!q.1) q.2).isSome = true := by
  obtain ⟨b,k⟩ := q
  have left (p u : Cache D R) :
      (∃ a, p.cacheQuery k r a ≠ none ∧ u a ≠ none) ↔
        (∃ a, p a ≠ none ∧ u a ≠ none) ∨ u k ≠ none := by
    constructor
    · rintro ⟨a, ha, hu⟩
      by_cases h : a = k
      · exact .inr (h ▸ hu)
      · left
        exact ⟨a,(QueryCache.cacheQuery_of_ne p r h ▸ ha),hu⟩
    · rintro (⟨a, hp, hu⟩ | hu)
      · refine ⟨a, ?_, hu⟩
        by_cases h : a = k
        · subst a; simp [QueryCache.cacheQuery_self]
        · simpa only [QueryCache.cacheQuery_of_ne p r h] using hp
      · exact ⟨k, by simp [QueryCache.cacheQuery_self], hu⟩
  cases b
  · simpa only [Tables.intersection, Tables.record, Tables.side, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true, Option.isSome_iff_ne_none, and_comm] using
      left c.pub c.priv
  · simpa only [Tables.intersection, Tables.record, Tables.side, Bool.not_true, Bool.false_eq_true,
      ite_false, ite_true, Option.isSome_iff_ne_none] using left c.priv c.pub

theorem Tables.record_tracked (c : Tables D R) (q : Bool × D) (r : R)
    (h : c.overlap = true ↔ c.intersection) :
    (c.record q r).overlap = true ↔ (c.record q r).intersection := by
  rw [Tables.record_intersection]
  obtain ⟨b,k⟩ := q
  cases b <;> simp only [Tables.record, Bool.false_eq_true, ite_false, ite_true,
    Bool.or_eq_true_iff, h]

-- Shared uses one cache key per address. Split draws independently on
-- each side's first hit, but retains within-side repeats exactly.
variable [SampleableType R]

def handler (shared : Bool) : QueryImpl (Roles D R) (StateT (Tables D R) ProbComp) where
  toFun q := fun c => do
    let (r, _) ← ((D →ₒ R).randomOracle q.2).run (if shared then c.shared else c.side q.1)
    return (r, c.record q r)

theorem handler_run (shared : Bool) (q : (Roles D R).Domain) (c : Tables D R) :
    ((handler shared) q).run c = (do
      let (r, _) ← ((D →ₒ R).randomOracle q.2).run (if shared then c.shared else c.side q.1)
      return (r, c.record q r)) := rfl

def bare : QueryImpl (Roles D R) (StateT (Cache D R) ProbComp) where
  toFun q := (D →ₒ R).randomOracle q.2

def Overlap (c : Tables D R) := c.overlap = true

omit [SampleableType R] in
private theorem record_overlap (c : Tables D R) (q : Bool × D) (r : R)
    (hit : c.overlap = true ∨ (c.side (!q.1) q.2).isSome = true) :
    Overlap (c.record q r) := by
  obtain ⟨b,a⟩ := q
  cases b <;> simp only [Tables.record, Bool.false_eq_true, ite_false, ite_true, Overlap]
  all_goals exact Bool.or_eq_true_iff.mpr hit

theorem preserves_overlap (shared : Bool) : QueryImpl.PreservesInv (handler (D := D) (R := R) shared) Overlap := by
  intro q c h z hz
  change z ∈ support (do
    let (r, _) ← ((D →ₒ R).randomOracle q.2).run (if shared then c.shared else c.side q.1)
    pure (r, c.record q r)) at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨⟨r,_⟩,_,hz⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst z
  exact record_overlap _ _ _ (.inl h)

theorem preserves_tracked (shared : Bool) :
    QueryImpl.PreservesInv (handler (D := D) (R := R) shared)
      (fun c => c.overlap = true ↔ c.intersection) := by
  intro q c h z hz
  rw [handler_run, mem_support_bind_iff] at hz
  obtain ⟨⟨r,_⟩,_,hz⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst z
  exact c.record_tracked q r h

theorem agree : QueryImpl.AgreeUntilBad (handler (D := D) (R := R) true) (handler false) Overlap := by
  refine QueryImpl.AgreeUntilBad.of_run_eq_or_bad ?_
  intro q c _
  by_cases h : (c.side (!q.1) q.2).isSome = true
  · right
    constructor <;> intro z hz
    all_goals
      simp only [handler_run, Bool.false_eq_true, ite_false, ite_true] at hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨⟨r,_⟩,_,hz⟩ := hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact record_overlap _ _ _ (.inr h)
  · left
    simp only [handler_run, Bool.false_eq_true, ite_false, ite_true]
    have other : c.side (!q.1) q.2 = none := by
      cases h' : c.side (!q.1) q.2 with
      | none => rfl
      | some _ => simp [h'] at h
    have same : c.shared q.2 = c.side q.1 q.2 := by
      obtain ⟨b,a⟩ := q
      cases b <;> simp [Tables.shared, Tables.side] at other ⊢
      · rw [other]; rfl
      · rw [other]; cases c.priv a <;> rfl
    rw [randomOracle.run_eq, randomOracle.run_eq, ← same]
    cases c.shared q.2 <;> simp only [bind_assoc, pure_bind]

omit [SampleableType R] in
private theorem record_merge (c : Tables D R) (q : Bool × D) (r : R)
    (compatible : c.shared q.2 = none ∨ c.shared q.2 = some r) :
    (c.record q r).shared = c.shared.cacheQuery q.2 r := by
  apply QueryCache.ext
  intro a
  by_cases h : a = q.2
  · subst a
    obtain ⟨b,a⟩ := q
    cases b
    · have pub : c.priv a = none ∨ c.priv a = some r := by
        cases h' : c.priv a with
        | none => exact .inl rfl
        | some x =>
          have hx : c.shared a = some x := by simp [Tables.shared, h']
          rw [hx] at compatible
          simpa using compatible
      rcases pub with h' | h' <;>
        simp [Tables.shared, Tables.record, QueryCache.cacheQuery_self, h']
    · simp [Tables.shared, Tables.record, QueryCache.cacheQuery_self]
  · obtain ⟨b,b'⟩ := q
    cases b <;> simp [Tables.shared, Tables.record, QueryCache.cacheQuery_of_ne, h]

private theorem shared_step (q : (Roles D R).Domain) (c : Tables D R) :
    (bare q).run c.shared = Prod.map id Tables.shared <$> ((handler true) q).run c := by
  simp only [bare, handler_run, QueryImpl.mk_apply, ite_true, randomOracle.run_eq]
  cases h : c.shared q.2 with
  | none =>
    simp only [bind_assoc, pure_bind, map_bind, map_pure, Prod.map, id_eq,
      record_merge _ _ _ (.inl h)]
  | some r =>
    simp only [pure_bind, map_pure, Prod.map, id_eq,
      record_merge _ _ _ (.inr h)]
    congr 2
    apply QueryCache.ext
    intro a
    by_cases e : a = q.2
    · subst a
      rw [QueryCache.cacheQuery_self, h]
    · rw [QueryCache.cacheQuery_of_ne _ _ e]

/-- The instrumented shared game really is one lazy oracle, even
after an overlap; dropping the log leaves exactly the original law. -/
theorem shared_run {α : Type} (program : OracleComp (Roles D R) α) (c : Tables D R) :
    (simulateQ bare program).run c.shared =ᵈ
      Prod.map id Tables.shared <$> (simulateQ (handler true) program).run c :=
  evalDistEq_simulateQ_run_map bare (handler true) Tables.shared (fun q s => by rw [shared_step]) program c

theorem split_advantage {α : Type} (program : OracleComp (Roles D R) α) (win : α → Prop) :
    ENNReal.absDiff
      Pr{let z ← (simulateQ bare program).run ∅}[win z.1]
      Pr{let z ← (simulateQ (handler false) program).run Tables.empty}[win z.1] ≤
      Pr{let z ← (simulateQ (handler false) program).run Tables.empty}[Overlap z.2] := by
  have h := (shared_run program Tables.empty).prEvent_eq (fun z => win z.1)
  simp only [Tables.empty, Tables.shared, QueryCache.empty_apply, Option.or_none, prEvent_norm,
    Prod.map, id_eq] at h
  change Pr{let z ← (simulateQ bare program).run ∅}[win z.1] =
    Pr{let z ← (simulateQ (handler true) program).run Tables.empty}[win z.1] at h
  rw [h, ENNReal.absDiff_le_iff]
  constructor
  · exact agree.prEvent_simulateQ_run_le_add_bad_right (preserves_overlap false) _ _ _
  · exact agree.symm.prEvent_simulateQ_run_le_add_bad_left (preserves_overlap false) _ _ _

def coins (σ : Type) : QueryImpl unifSpec (StateT σ ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp)

private theorem coins_run (σ : Type) (s : σ) (q : unifSpec.Domain) :
    (coins σ q).run s =
      (fun x => (x,s)) <$> ((QueryImpl.ofLift unifSpec ProbComp) q) := by
  rw [coins, QueryImpl.liftTarget_apply, StateT.run_liftM, bind_pure_comp]

def rawHandler (shared : Bool) :
    QueryImpl (unifSpec + Roles D R) (StateT (Tables D R) ProbComp) :=
  coins (Tables D R) + handler (D := D) (R := R) shared

def rawBare : QueryImpl (unifSpec + Roles D R) (StateT (Cache D R) ProbComp) :=
  coins (Cache D R) + bare (D := D) (R := R)

theorem raw_preserves_overlap (shared : Bool) :
    QueryImpl.PreservesInv (rawHandler (D := D) (R := R) shared) Overlap := by
  intro q c h z hz
  cases q with
  | inl q =>
    rw [rawHandler, QueryImpl.add_apply_inl, coins_run, support_map] at hz
    obtain ⟨_,_,rfl⟩ := hz
    exact h
  | inr q =>
    rw [rawHandler, QueryImpl.add_apply_inr] at hz
    exact preserves_overlap shared q c h z hz

theorem raw_agree : QueryImpl.AgreeUntilBad
    (rawHandler (D := D) (R := R) true) (rawHandler false) Overlap := by
  unfold rawHandler
  exact (QueryImpl.AgreeUntilBad.of_run_eq (fun _ _ _ => rfl)).add agree

/-- Auxiliary uniform queries, for instance the caller's own coins, do
not touch either role cache. -/
theorem raw_shared_run {α : Type} (program : OracleComp (unifSpec + Roles D R) α)
    (c : Tables D R) :
    (simulateQ rawBare program).run c.shared =ᵈ
      Prod.map id Tables.shared <$> (simulateQ (rawHandler true) program).run c := by
  apply evalDistEq_simulateQ_run_map rawBare (rawHandler true) Tables.shared
  intro q s
  cases q with
  | inl q =>
    simp only [rawBare, rawHandler, QueryImpl.add_apply_inl]
    rfl
  | inr q => rw [rawBare, rawHandler, QueryImpl.add_apply_inr, QueryImpl.add_apply_inr, shared_step]

theorem raw_split_advantage {α : Type} (program : OracleComp (unifSpec + Roles D R) α)
    (win : α → Prop) :
    ENNReal.absDiff
      Pr{let z ← (simulateQ rawBare program).run ∅}[win z.1]
      Pr{let z ← (simulateQ (rawHandler false) program).run Tables.empty}[win z.1] ≤
      Pr{let z ← (simulateQ (rawHandler false) program).run Tables.empty}[Overlap z.2] := by
  have h := (raw_shared_run program Tables.empty).prEvent_eq (fun z => win z.1)
  simp only [Tables.empty, Tables.shared, QueryCache.empty_apply, Option.or_none, prEvent_norm,
    Prod.map, id_eq] at h
  change Pr{let z ← (simulateQ rawBare program).run ∅}[win z.1] =
    Pr{let z ← (simulateQ (rawHandler true) program).run Tables.empty}[win z.1] at h
  rw [h, ENNReal.absDiff_le_iff]
  constructor
  · exact raw_agree.prEvent_simulateQ_run_le_add_bad_right (raw_preserves_overlap false) _ _ _
  · exact raw_agree.symm.prEvent_simulateQ_run_le_add_bad_left (raw_preserves_overlap false) _ _ _

end P521.TwoRoleOracle
