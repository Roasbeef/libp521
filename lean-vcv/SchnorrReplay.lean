import SchnorrOracle
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
An adaptive lazy-oracle hop for Schnorr's masked nonce addresses.
Only the nonce domain is varied; auxiliary and challenge answers
remain common and arbitrary.
-/
namespace P521.Spec.Security.Nonce

open OracleComp OracleSpec
open scoped ENNReal

def Request.mask (s : Request) (sp : Profile) := derive sp 66 "schnorr/aux" [s.aux]

def Request.masked (s : Request) (sp : Profile) :=
  (be 66 s.secret).zipWith (· ^^^ ·) (s.mask sp)

private theorem unmask (a b : Bytes) (h : a.size = b.size) :
    (a.zipWith (· ^^^ ·) b).zipWith (· ^^^ ·) b = a := by
  apply Array.ext
  · simp [h]
  intro i hi hj
  simp only [Array.getElem_zipWith, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

theorem Request.recover (s : Request) (sp : Profile) (h : (s.mask sp).size = 66)
    (bound : s.secret < 256^66) :
    num ((s.masked sp).zipWith (· ^^^ ·) (s.mask sp)) = s.secret := by
  rw [Request.masked, unmask _ _ (by simp [be, h]), Triple.num_be _ _ bound]

-- A raw caller need not submit a parsed tuple. The first field of a
-- nonce input has a public offset and, for a 66-byte aux mask, fixed size.
def nonceOffset (sp : Profile) : Nat :=
  (frame (text "libp521/v1") ++ frame (text sp.id) ++
    frame (text "schnorr/nonce") ++ be 8 98 ++ be 8 66).size

def candidate (sp : Profile) (aux raw : Bytes) : Nat :=
  num ((raw.extract (nonceOffset sp) (nonceOffset sp + 66)).zipWith
    (· ^^^ ·) (derive sp 66 "schnorr/aux" [aux]))

theorem Request.masked_width (s : Request) (sp : Profile) (width : (s.mask sp).size = 66) :
    (s.masked sp).size = 66 := by simp [Request.masked, be, width]

theorem Request.candidate_of_hit (s : Request) (sp : Profile) (raw : Bytes)
    (width : (s.mask sp).size = 66) (bound : s.secret < 256^66)
    (hit : raw = s.address sp) :
    candidate sp s.aux raw = s.secret := by
  subst raw
  let hdr := frame (text "libp521/v1") ++ frame (text sp.id) ++
    frame (text "schnorr/nonce") ++ be 8 98 ++ be 8 66
  have bytes : s.address sp = hdr ++ (s.masked sp ++ (frame s.pk ++ frame s.m)) := by
    change query sp.id 98 "schnorr/nonce" [s.masked sp,s.pk,s.m] = _
    unfold query derive
    simp only [List.foldl_cons, List.foldl_nil, frame, ← Array.append_assoc,
      s.masked_width sp width, hdr]
  have cut : (s.address sp).extract (nonceOffset sp) (nonceOffset sp + 66) = s.masked sp := by
    rw [bytes]
    change (hdr ++ (s.masked sp ++ (frame s.pk ++ frame s.m))).extract
      hdr.size (hdr.size + 66) = _
    rw [Array.extract_append_right, ← s.masked_width sp width, Array.extract_append_left]
    exact Array.extract_eq_self_of_le le_rfl
  simpa only [candidate, cut, Request.mask] using s.recover sp width bound

theorem Request.secret_range (s : Request) (h : s.valid) : 0 < s.secret ∧ s.secret < n := by
  have hk : s.sk.size = 66 ∧ 0 < num s.sk ∧ num s.sk < n := by
    by_contra bad
    have impossible := h.1
    simp [publicX, guard, bad] at impossible
  unfold Request.secret signed
  split
  · exact hk.2
  · rw [Nat.mod_eq_of_lt (by omega : n - num s.sk < n)]
    exact ⟨by omega, by omega⟩

def Request.publicTag (s : Request) (sp : Profile) : Bytes × Bytes × Bytes :=
  (s.mask sp, s.pk, s.m)

-- For one normalized signing key, the private nonce cache can be
-- indexed by public values without changing which requests replay.
-- In particular, distinct aux values with equal masks *still replay*.
theorem Request.address_eq_iff (s t : Request) (sp : Profile)
    (secret : s.secret = t.secret)
    (sw : (s.mask sp).size = 66) (tw : (t.mask sp).size = 66)
    (sm : s.m.size < 2^64) (tm : t.m.size < 2^64) :
    s.address sp = t.address sp ↔ s.publicTag sp = t.publicTag sp := by
  change query sp.id 98 "schnorr/nonce" [s.masked sp,s.pk,s.m] =
    query sp.id 98 "schnorr/nonce" [t.masked sp,t.pk,t.m] ↔ _
  constructor
  · intro same
    have sf : ∀ b ∈ [s.masked sp,s.pk,s.m], b.size < 2^64 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b (rfl | rfl | rfl)
      · rw [s.masked_width sp sw]; decide
      · simp [Request.pk, be]
      · exact sm
    have tf : ∀ b ∈ [t.masked sp,t.pk,t.m], b.size < 2^64 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b (rfl | rfl | rfl)
      · rw [t.masked_width sp tw]; decide
      · simp [Request.pk, be]
      · exact tm
    have parts := (query_inj (by decide : (text "schnorr/nonce").size < 2^64)
      (by decide : (text "schnorr/nonce").size < 2^64)
      (by decide : 98 < 2^64) (by decide : 98 < 2^64) sf tf same).2.2
    simp only [List.cons.injEq, and_true] at parts
    have commute (a b : Bytes) :
        a.zipWith (· ^^^ ·) b = b.zipWith (· ^^^ ·) a := by
      apply Array.ext
      · simp [min_comm]
      intro i hi hj
      simp only [Array.getElem_zipWith, UInt8.xor_comm]
    have e := parts.1
    rw [Request.masked, Request.masked, secret, commute (be 66 t.secret) (s.mask sp),
      commute (be 66 t.secret) (t.mask sp)] at e
    have un := congrArg (fun a : Bytes => a.zipWith (· ^^^ ·) (be 66 t.secret)) e
    rw [unmask _ _ (by simp [sw, be]), unmask _ _ (by simp [tw, be])] at un
    exact Prod.ext un (Prod.ext parts.2.1 parts.2.2)
  · rintro tags
    have masks := congrArg Prod.fst tags
    have keys := congrArg (fun x => x.2.1) tags
    have msgs := congrArg (fun x => x.2.2) tags
    change s.mask sp = t.mask sp at masks
    change s.pk = t.pk at keys
    change s.m = t.m at msgs
    rw [keys, msgs, Request.masked, Request.masked, secret, masks]

abbrev Roles := (Bool × Bytes) →ₒ Draw

structure Tables where
  priv : Cache
  pub : Cache
  overlap : Bool

def Tables.empty : Tables := ⟨∅, ∅, false⟩
def Tables.side (c : Tables) (privateSide : Bool) := if privateSide then c.priv else c.pub
def Tables.shared (c : Tables) : Cache := ⟨fun a => (c.priv a).or (c.pub a)⟩

def Tables.record (c : Tables) (q : Bool × Bytes) (r : Draw) : Tables :=
  let seen := (c.side (!q.1) q.2).isSome
  if q.1 then ⟨c.priv.cacheQuery q.2 r, c.pub, c.overlap || seen⟩
  else ⟨c.priv, c.pub.cacheQuery q.2 r, c.overlap || seen⟩

-- Shared uses one cache key per address. Split draws independently on
-- each side's first hit, but retains within-side repeats exactly.
def handler (shared : Bool) : QueryImpl Roles (StateT Tables ProbComp) where
  toFun q := fun c => do
    let (r, _) ← (oracle.randomOracle q.2).run (if shared then c.shared else c.side q.1)
    return (r, c.record q r)

theorem handler_run (shared : Bool) (q : Roles.Domain) (c : Tables) :
    ((handler shared) q).run c = (do
      let (r, _) ← (oracle.randomOracle q.2).run (if shared then c.shared else c.side q.1)
      return (r, c.record q r)) := rfl

def bare : QueryImpl Roles (StateT Cache ProbComp) where
  toFun q := oracle.randomOracle q.2

def Overlap (c : Tables) := c.overlap = true

private theorem record_overlap (c : Tables) (q : Bool × Bytes) (r : Draw)
    (hit : c.overlap = true ∨ (c.side (!q.1) q.2).isSome = true) :
    Overlap (c.record q r) := by
  obtain ⟨b,a⟩ := q
  cases b <;> simp only [Tables.record, Bool.false_eq_true, ite_false, ite_true, Overlap]
  all_goals exact Bool.or_eq_true_iff.mpr hit

theorem preserves_overlap (shared : Bool) : QueryImpl.PreservesInv (handler shared) Overlap := by
  intro q c h z hz
  change z ∈ support (do
    let (r, _) ← (oracle.randomOracle q.2).run (if shared then c.shared else c.side q.1)
    pure (r, c.record q r)) at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨⟨r,_⟩,_,hz⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst z
  exact record_overlap _ _ _ (.inl h)

theorem agree : QueryImpl.AgreeUntilBad (handler true) (handler false) Overlap := by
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
    cases c.shared q.2 <;> rfl

private theorem record_merge (c : Tables) (q : Bool × Bytes) (r : Draw)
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

private theorem shared_step (q : Roles.Domain) (c : Tables) :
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
theorem shared_run {α : Type} (program : OracleComp Roles α) (c : Tables) :
    (simulateQ bare program).run c.shared =ᵈ
      Prod.map id Tables.shared <$> (simulateQ (handler true) program).run c :=
  evalDistEq_simulateQ_run_map bare (handler true) Tables.shared (fun q s => by rw [shared_step]) program c

theorem split_advantage {α : Type} (program : OracleComp Roles α) (win : α → Prop) :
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

-- These operations can be interleaved adaptively in one program. As
-- written only the 98-byte nonce cell is varied in the lazy-ROM hop.
def askSign (sp : Profile) (s : Request) : OracleComp Roles (Option Bytes) := do
  let draw ← HasQuery.query (spec := Roles) (true, s.address sp)
  return sampled sp s draw

def askProbe (a : Bytes) : OracleComp Roles Draw :=
  HasQuery.query (spec := Roles) (false, a)

end P521.Spec.Security.Nonce
