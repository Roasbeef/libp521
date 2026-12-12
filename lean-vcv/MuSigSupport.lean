import MuSigReplay
import WideScalar

/-!
Choose the same answer at each cache miss as a fixed replay table.
A later hit has to return the same bytes. This realizes the deterministic
replay inside the support of the lazy game without giving the strategy
the seed tape or programming any previously observed answer.
-/
namespace P521.Spec.Security.MuSig

open OracleComp OracleSpec

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

/-- Only 98-byte nonce reads are sampled in this experiment. -/
def FullWidth (sp : Profile) := ∀ q, (sp.expand q 98).size = 98

private theorem cached_width (sp : Profile) (wide : FullWidth sp) (f : Cache) :
    FullWidth (cached sp f) := by
  intro q
  cases h : f q <;> simp [cached,h,wide q,be]

/-- The actual lazy cache may contain fewer entries than the replay.
    Every answer already observed must agree byte for byte. -/
def Agrees (target : Profile) (c : Cache) : Prop :=
  ∀ q x, c q = some x → target.expand q 98 = be 98 x.val

theorem agrees_empty (target : Profile) : Agrees target ∅ := by
  intro q x h
  cases h

private theorem read_support (target : Profile) (wide : FullWidth target)
    (c : Cache) (same : Agrees target c) (q : Bytes) :
    ∃ (x : Draw) (t : Cache), (x,t) ∈ support ((nonceSpec.randomOracle q).run c) ∧
      t q = some x ∧ Agrees target t ∧ ∀ a y, c a = some y → t a = some y := by
  rw [randomOracle.run_eq]
  cases atQ : c q with
  | some x =>
    exact ⟨x,c,by simp,atQ,same,fun _ _ h => h⟩
  | none =>
    let buf := (⟨target.expand q 98,wide q⟩ : {bs : Bytes // bs.size = 98})
    let x := wideIndex buf
    have bytes : target.expand q 98 = be 98 x.val :=
      congrArg Subtype.val (wideBytes_index buf).symm
    refine ⟨x,c.cacheQuery q x,?_,QueryCache.cacheQuery_self _ _ _,?_,?_⟩
    · exact (mem_support_bind_iff _ _ _).mpr ⟨x,by simp,by simp⟩
    · intro a y hit
      by_cases eq : a = q
      · subst a
        rw [QueryCache.cacheQuery_self] at hit
        rw [← Option.some.inj hit]
        exact bytes
      rw [QueryCache.cacheQuery_of_ne _ _ eq] at hit
      exact same _ _ hit
    · intro a y hit
      have ne : a ≠ q := by
        rintro rfl
        rw [atQ] at hit
        contradiction
      rwa [QueryCache.cacheQuery_of_ne _ _ ne]

private theorem run_support (sp : Profile) (wide : FullWidth sp) (f : Cache)
    (s : Session) (valid : s.valid) (c : Cache) (same : Agrees (cached sp f) c) :
    ∃ t, (start (cached sp f) s.group s.index s.secret s.message s.fresh,t) ∈
      support (run sp s c) ∧ Agrees (cached sp f) t := by
  have width := cached_width sp wide f
  obtain ⟨x,b,first,ha,hb,_⟩ := read_support _ width c same (s.request sp.id .first)
  obtain ⟨y,t,second,hc,ht,keep⟩ := read_support _ width b hb (s.request sp.id .second)
  have goal := start_eq_sampled (cached sp f) valid x y (hb _ _ ha) (ht _ _ hc)
  have actual : start (cached sp t) s.group s.index s.secret s.message s.fresh =
      sampled s x y := by
    apply start_eq_sampled _ valid
    · simp [cached,keep _ _ ha]
    · simp [cached,hc]
  refine ⟨t,?_,ht⟩
  unfold run
  refine (mem_support_bind_iff _ _ _).mpr ⟨_,first,?_⟩
  refine (mem_support_bind_iff _ _ _).mpr ⟨_,second,?_⟩
  simp [actual,goal]

/-- One deterministic step can be realized from any agreeing partial
    cache. The game can add the entries it needs and leaves earlier
    answers intact. -/
theorem step_support (sp : Profile) (wide : FullWidth sp) (f : Cache) (clean : Clean sp f)
    (d : Nat) (cmd : Command) (st : State) (c : Cache) (same : Agrees (cached sp f) c) :
    let out := replayStep (cached sp f) d cmd st
    ∃ t, Agrees (cached sp f) t ∧
      (out.1,{out.2 with cache := t}) ∈ support (step run sp d cmd {st with cache := c}) := by
  cases cmd with
  | probe mode j fields =>
    obtain ⟨x,t,mem,hit,ht,_⟩ :=
      read_support _ (cached_width sp wide f) _ same (query sp.id 98 (label mode j) fields)
    refine ⟨t,ht,(mem_support_bind_iff _ _ _).mpr ⟨_,mem,?_⟩⟩
    simp only [support_pure,Set.mem_singleton_iff,replayStep,derive_eq,
      show (cached sp f).id = sp.id from rfl,ht _ _ hit]
  | finish h m pairs =>
    refine ⟨c,same,?_⟩
    simp only [replayStep,attempt_cached _ _ _ _ _ _ clean,step,support_pure,
      Set.mem_singleton_iff]
    cases (attempt sp (st.handles[h]?.join) d m pairs).2 <;> rfl
  | begin g i bound =>
    simp only [replayStep,step]
    cases tape : st.seeds with
    | nil => exact ⟨c,same,by simp [tape]⟩
    | cons u rest =>
      dsimp only
      split
      · rename_i valid
        obtain ⟨t,mem,ht⟩ := run_support sp wide f _ valid _ same
        refine ⟨t,ht,(mem_support_bind_iff _ _ _).mpr ⟨_,mem,?_⟩⟩
        dsimp only
        cases start (cached sp f) g i d bound (be 32 u.val) <;> simp
      · rename_i bad
        refine ⟨c,same,?_⟩
        simp only [invalid_start (cached sp f) _ bad,support_pure,Set.mem_singleton_iff]

/-- A fixed seed tape preserves the final handles and unused seeds in
    addition to the public replies. Only the lazy cache may differ. -/
theorem play_support (sp : Profile) (wide : FullWidth sp) (f : Cache) (clean : Clean sp f)
    (d : Nat) (a : Strategy) (steps : Nat) (history : List Reply)
    (st : State) (c : Cache) (same : Agrees (cached sp f) c) :
    let out := replayPlay (cached sp f) d a steps history st
    ∃ t, Agrees (cached sp f) t ∧ (out.1,{out.2 with cache := t}) ∈
      support (play run sp d a steps history {st with cache := c}) := by
  induction steps generalizing history st c with
  | zero => exact ⟨c,same,by simp [play,replayPlay]⟩
  | succ n ih =>
    let z := replayStep (cached sp f) d (a history) st
    obtain ⟨t,ht,first⟩ := step_support sp wide f clean d (a history) st c same
    obtain ⟨u,hu,rest⟩ := ih (z.1 :: history) z.2 t ht
    exact ⟨u,hu,(mem_support_bind_iff _ _ _).mpr ⟨_,first,rest⟩⟩

theorem replay_support (sp : Profile) (wide : FullWidth sp) (f : Cache) (clean : Clean sp f)
    (d : Nat) (a : Strategy) (us : List Seed) (history : List Reply)
    (st : State) (c : Cache) (same : Agrees (cached sp f) c) :
    replayPublic (cached sp f) d a us history st ∈
      support (transcript run sp d a us.length history {st with cache := c}) := by
  induction us generalizing history st c with
  | nil => simp [replayPublic,transcript]
  | cons u us ih =>
    obtain ⟨t,ht,first⟩ :=
      step_support sp wide f clean d (a history) {st with seeds := [u]} c same
    apply (mem_support_bind_iff _ _ _).mpr
    refine ⟨u,by simp,(mem_support_bind_iff _ _ _).mpr ⟨_,first,?_⟩⟩
    exact ih _ _ t ht

/-- Replay characterizes possible public histories. It does not
    determine how likely those histories are. -/
theorem support_iff_replays (sp : Profile) (wide : FullWidth sp) (d : Nat)
    (a : Strategy) (steps : Nat) (h : List Reply) :
    h ∈ support (transcript run sp d a steps [] ⟨∅,[],[]⟩) ↔ Replays sp d a steps h := by
  constructor
  · intro mem
    obtain ⟨f,us,clean,_,len,replay⟩ :=
      transcript_replay sp d a steps [] ⟨∅,[],[]⟩ (clean_empty sp) h mem
    exact ⟨f,us,clean,len,replay⟩
  · rintro ⟨f,us,clean,rfl,rfl⟩
    exact replay_support sp wide f clean d a us [] ⟨f,[],[]⟩ ∅ (agrees_empty _)

/-- A fresh run can overwrite an earlier answer. The chance of seeing
    a history outside the cached game's support is at most the prior-hit
    budget, even for an adaptive choice of the commands. -/
theorem fresh_outside (sp : Profile) (d : Nat) (a : Strategy)
    (fits : ∀ history, Fits d (a history)) (steps : Nat) :
    let initial : State := ⟨∅,[],[]⟩
    Pr{let h ← transcript fresh sp d a steps [] initial}[
      h ∉ support (transcript run sp d a steps [] initial)] ≤ hitBudget steps 0 := by
  intro initial
  let bad := fun h => h ∉ support (transcript run sp d a steps [] initial)
  have gap := (ENNReal.absDiff_le_iff.mp (empty_transcript sp d a fits steps bad)).2
  have zero : Pr{let h ← transcript run sp d a steps [] initial}[bad h] = 0 := by
    apply prEvent_eq_zero_of_forall_mem_support
    exact fun _ hit miss => miss hit
  change Pr{let h ← transcript fresh sp d a steps [] initial}[bad h] ≤
    Pr{let h ← transcript run sp d a steps [] initial}[bad h] + _ at gap
  rwa [zero,zero_add] at gap

theorem cached_empty (sp : Profile) : cached sp ∅ = sp := by
  unfold cached
  congr 1
  funext q w
  simp

end P521.Spec.Security.MuSig
