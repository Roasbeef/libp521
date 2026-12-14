import MuSigFixed
import MuSigAdaptiveBound

/-!
Replay a lazy nonce experiment with a single fixed profile. The profile
uses the final cache for nonce reads and the original expansion for the
binding coefficient and Schnorr challenge. The draft decides whether to
return a pair or share, including for malformed requests.
-/
namespace P521.Spec.Security.MuSig

open OracleComp OracleSpec
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

/-- The draft never samples. The profile supplies both nonce blocks,
    and the caller supplies the seed tape. -/
def replayStep (sp : Profile) (d : Nat) (cmd : Command) (st : State) : Reply × State :=
  match cmd with
  | .begin g i m =>
    match st.seeds with
    | [] => (.rejected, st)
    | u :: more =>
      let rest := {st with seeds := more}
      match start sp g i d m (be 32 u.val) with
      | none => (.rejected, rest)
      | some t => (.began st.handles.length t.pair,
          {rest with handles := st.handles ++ [some t]})
  | .finish h m pairs =>
    let out := (attempt sp (st.handles[h]?.join) d m pairs).2
    let reply := match out with | none => Reply.rejected | some z => Reply.finished z
    (reply, st.consume h)
  | .probe mode slot fields => (.answer (derive sp 98 (label mode slot) fields), st)

private def Extends (c t : Cache) := ∀ q x, c q = some x → t q = some x

private theorem Extends.trans {a b c : Cache} (ab : Extends a b) (bc : Extends b c) :
    Extends a c := fun q x hit => bc q x (ab q x hit)

private theorem read_once (sp : Profile) (c : Cache) (clean : Clean sp c)
    (mode : Option Bytes) (j : Slot) (fields : List Bytes) (x : Draw) (t : Cache)
    (hit : (x,t) ∈ support
      ((nonceSpec.randomOracle (query sp.id 98 (label mode j) fields)).run c)) :
    Clean sp t ∧ Extends c t ∧ t (query sp.id 98 (label mode j) fields) = some x := by
  rw [randomOracle.run_eq] at hit
  split at hit
  · rename_i found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_mem_support_pure _ hit)
    exact ⟨clean,fun _ _ h => h,found⟩
  · rename_i miss
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hit
    obtain ⟨_,_,rfl,rfl⟩ := hit
    refine ⟨clean.store_nonce mode j fields _,?_,QueryCache.cacheQuery_self _ _ _⟩
    intro q v hv
    have ne : q ≠ query sp.id 98 (label mode j) fields := by
      rintro rfl
      rw [miss] at hv
      contradiction
    rwa [QueryCache.cacheQuery_of_ne _ _ ne]

private theorem run_result (sp : Profile) (s : Session) (c : Cache) (clean : Clean sp c)
    (hs : s.valid) (sec : Option Secrets) (t : Cache)
    (reach : (sec,t) ∈ support (run sp s c)) :
    Clean sp t ∧ Extends c t ∧ ∀ f, Extends t f →
      start (cached sp f) s.group s.index s.secret s.message s.fresh = sec := by
  unfold run at reach
  obtain ⟨⟨x,b⟩,hx,h⟩ := mem_support_bind_peel _ _ reach
  obtain ⟨⟨y,u⟩,hy,e⟩ := mem_support_bind_peel _ _ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_mem_support_pure _ e)
  obtain ⟨cleanB,ab,first⟩ := read_once sp c clean s.message .first s.fields x b hx
  obtain ⟨cleanT,bt,second⟩ := read_once sp b cleanB s.message .second s.fields y t hy
  refine ⟨cleanT,ab.trans bt,?_⟩
  intro f tf
  have fixed (v : Cache) (tv : Extends t v) :
      start (cached sp v) s.group s.index s.secret s.message s.fresh = sampled s x y := by
    have a : v (s.request sp.id .first) = some x := tv _ _ (bt _ _ first)
    have b : v (s.request sp.id .second) = some y := tv _ _ second
    apply start_eq_sampled _ hs
    · simp [cached,a]
    · simp [cached,b]
  exact (fixed f tf).trans (fixed t fun _ _ h => h).symm

theorem invalid_start (sp : Profile) (s : Session) (bad : ¬s.valid) :
    start sp s.group s.index s.secret s.message s.fresh = none := by
  unfold start
  by_cases h : 0 < s.secret ∧ s.secret < n ∧ s.fresh.size = 32
  · cases key : s.group.keys[s.index]? with
    | none => simp [h]
    | some k =>
      have ne : pack (base s.secret) ≠ k := by
        rintro rfl
        exact bad ⟨h,key⟩
      simp [guard,h,ne]
  · simp [guard,h]

-- Quantify over later caches so the induction can replay this command
-- with the very same profile as every subsequent command.
private theorem replay_one (sp : Profile) (d : Nat) (cmd : Command) (st : State)
    (clean : Clean sp st.cache) (z : Reply × State)
    (reach : z ∈ support (step run sp d cmd st)) :
    Clean sp z.2.cache ∧ Extends st.cache z.2.cache ∧
    ∀ f, Extends z.2.cache f → Clean sp f →
      replayStep (cached sp f) d cmd {st with cache := f} = (z.1,{z.2 with cache := f}) := by
  cases cmd with
  | probe mode j fields =>
    obtain ⟨⟨x,t⟩,hx,h⟩ := mem_support_bind_peel _ _ reach
    obtain ⟨ok,ext,hit⟩ := read_once sp st.cache clean mode j fields x t hx
    rw [eq_of_mem_support_pure _ h]
    refine ⟨ok,ext,?_⟩
    intro f tf _
    have addr : f (query sp.id 98 (label mode j) fields) = some x := tf _ _ hit
    simp [replayStep,derive_eq,cached,addr]
  | finish h m pairs =>
    rw [eq_of_mem_support_pure _ reach]
    refine ⟨clean,fun _ _ h => h,?_⟩
    intro f _ cf
    simp only [replayStep,attempt_cached _ _ _ _ _ _ cf]
    cases (attempt sp (st.handles[h]?.join) d m pairs).2 <;> rfl
  | begin g i m =>
    simp only [step] at reach
    cases tape : st.seeds with
    | nil =>
      simp only [tape] at reach
      rw [eq_of_mem_support_pure _ reach]
      exact ⟨clean,fun _ _ h => h,fun _ _ _ => by simp [replayStep,tape]⟩
    | cons seed more =>
      simp only [tape] at reach
      split at reach
      · rename_i valid
        obtain ⟨⟨sec,t⟩,hs,mem⟩ := mem_support_bind_peel _ _ reach
        obtain ⟨ok,ext,same⟩ := run_result sp _ _ clean valid sec t hs
        cases sec <;> rw [eq_of_mem_support_pure _ mem] <;>
          refine ⟨ok,ext,?_⟩ <;> intro f tf _ <;>
          simp only [replayStep,same f tf]
      · rename_i bad
        rw [eq_of_mem_support_pure _ reach]
        refine ⟨clean,fun _ _ h => h,?_⟩
        intro f _ _
        simp only [replayStep,invalid_start (cached sp f) _ bad]

def replayPlay (sp : Profile) (d : Nat) (strategy : Strategy) :
    Nat → List Reply → State → List Reply × State
  | 0, history, st => (history, st)
  | k+1, history, st =>
    let (reply,next) := replayStep sp d (strategy history) st
    replayPlay sp d strategy k (reply :: history) next

/-- Every supported run agrees with deterministic draft execution using
    one final table. This includes every reply and the private state. -/
theorem play_replay (sp : Profile) (d : Nat) (strategy : Strategy)
    (steps : Nat) (history : List Reply) (st : State) (clean : Clean sp st.cache)
    (z : List Reply × State) (reach : z ∈ support (play run sp d strategy steps history st)) :
    Clean sp z.2.cache ∧ (∀ q x, st.cache q = some x → z.2.cache q = some x) ∧
      replayPlay (cached sp z.2.cache) d strategy steps history
        {st with cache := z.2.cache} = z := by
  induction steps generalizing history st with
  | zero =>
    rw [eq_of_mem_support_pure _ reach]
    exact ⟨clean,fun _ _ h => h,rfl⟩
  | succ n ih =>
    obtain ⟨⟨reply,next⟩,one,rest⟩ := mem_support_bind_peel _ _ reach
    obtain ⟨ok,ext,first⟩ := replay_one sp d _ st clean _ one
    obtain ⟨last,sub,replay⟩ := ih _ next ok rest
    refine ⟨last,ext.trans sub,?_⟩
    rw [replayPlay,first _ sub last]
    exact replay

-- The public transcript samples once per command. As in transcript,
-- only Begin looks at the seed. Replaying needs no further samples.
def replayPublic (sp : Profile) (d : Nat) (strategy : Strategy) :
    List Seed → List Reply → State → List Reply
  | [], history, _ => history
  | u :: rest, history, st =>
    let (reply,next) := replayStep sp d (strategy history) {st with seeds := [u]}
    replayPublic sp d strategy rest (reply :: history) next

theorem transcript_replay (sp : Profile) (d : Nat) (strategy : Strategy)
    (steps : Nat) (history : List Reply) (st : State) (clean : Clean sp st.cache)
    (h : List Reply) (reach : h ∈ support (transcript run sp d strategy steps history st)) :
    ∃ (f : Cache) (us : List Seed), Clean sp f ∧
      (∀ q x, st.cache q = some x → f q = some x) ∧ us.length = steps ∧
      replayPublic (cached sp f) d strategy us history {st with cache := f} = h := by
  induction steps generalizing history st with
  | zero =>
    rw [eq_of_mem_support_pure _ reach]
    exact ⟨st.cache,[],clean,fun _ _ h => h,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,_,rest⟩ := mem_support_bind_peel _ _ reach
    obtain ⟨⟨reply,next⟩,one,more⟩ := mem_support_bind_peel _ _ rest
    obtain ⟨ok,ext,first⟩ := replay_one sp d _ {st with seeds := [u]} clean _ one
    obtain ⟨f,us,cf,sub,len,replay⟩ := ih _ next ok more
    refine ⟨f,u :: us,cf,ext.trans sub,by simp [len],?_⟩
    rw [replayPublic,first _ sub cf]
    exact replay

/-- A public history has a witness consisting of one nonce table and
    one seed per command. Neither witness is given to the strategy. -/
def Replays (sp : Profile) (d : Nat) (strategy : Strategy) (steps : Nat) (h : List Reply) :=
  ∃ (f : Cache) (us : List Seed), Clean sp f ∧ us.length = steps ∧
    replayPublic (cached sp f) d strategy us [] ⟨f,[],[]⟩ = h

/-- Resampling both blocks can break consistency with earlier queries.
    The adaptive prior-hit bound pays for all histories without a replay. -/
theorem fresh_replay_bound (sp : Profile) (d : Nat) (strategy : Strategy)
    (fits : ∀ history, Fits d (strategy history)) (steps : Nat) :
    Pr{let h ← transcript fresh sp d strategy steps [] ⟨∅,[],[]⟩}[
      ¬Replays sp d strategy steps h] ≤ hitBudget steps 0 := by
  let bad := fun h => ¬Replays sp d strategy steps h
  have gap := (ENNReal.absDiff_le_iff.mp (empty_transcript sp d strategy fits steps bad)).2
  have zero : Pr{let h ← transcript run sp d strategy steps [] ⟨∅,[],[]⟩}[bad h] = 0 := by
    apply prEvent_eq_zero_of_forall_mem_support
    intro h reach badRun
    obtain ⟨f,us,cf,_,len,same⟩ :=
      transcript_replay sp d strategy steps [] ⟨∅,[],[]⟩ (clean_empty sp) h reach
    exact badRun ⟨f,us,cf,len,same⟩
  rw [zero,zero_add] at gap
  exact gap

open scoped ENNReal in
theorem hitBudget_closed (s q : Nat) :
    hitBudget s q = ((s*q + s*(s-1) : Nat) : ℝ≥0∞) / (256^32 : Nat) := by
  induction s generalizing q with
  | zero => simp [hitBudget]
  | succ s ih =>
    rw [hitBudget,ih,← ENNReal.add_div,← Nat.cast_add]
    congr 2
    cases s with
    | zero => simp
    | succ s =>
      simp only [Nat.add_sub_cancel]
      ring

end P521.Spec.Security.MuSig
