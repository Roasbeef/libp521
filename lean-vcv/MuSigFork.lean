import MuSigForgery
import ShortChallenge

/-!
The final Schnorr challenge commits to the aggregate key, nonce and
message. A challenger must allow the caller to choose the aggregate
key after making queries. A fork for one fixed public key would miss
this case.

We use VCVio's managed oracle to sample a new 256-bit challenge on each cache
miss. The fork returns both final signatures and a scalar for the
aggregate key in those signatures. The individual signer keys are
not part of the challenge address.
-/
namespace P521.Spec.Security.MuSig.AggregateFork

open OracleComp OracleSpec SchnorrCurve FiatShamir
open scoped ENNReal

open SchnorrCurve.Short256 (E embed)
noncomputable section

set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

local instance : DecidableEq Point := Classical.decEq _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : UniformAnswerMeasure (Unit →ₒ E) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- Fix the coefficient and target before drawing the challenge. Multiplying
    by a nonzero key coefficient preserves injectivity. The draw still has
    only 2^256 possible values even though the product lives in ZMod n. -/
theorem weighted_hit (a target : Scalar) (ha : a ≠ 0) :
    Pr{let e ← $ᵗ E}[embed e * a = target] ≤ ((2 : ℝ≥0∞)^256)⁻¹ := by
  by_cases h : ∃ c : E, embed c * a = target
  · obtain ⟨c,rfl⟩ := h
    refine (prEvent_mono _ _ (fun e => e = c) (fun e eq =>
      Short256.inj (mul_right_cancel₀ ha eq))).trans ?_
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
    exact Short256.challenge_cost.le
  · have none : ∀ c : E, embed c * a ≠ target := not_exists.mp h
    simp [none]

abbrev Commitment := Option PackedPoint × Option PackedPoint
abbrev Witness := Option PackedPoint × Scalar

/-- Keep the roster in the output, outside the challenge address.
    An absent roster denotes an aborted attempt. -/
structure Response where
  roster : Option (List Bytes)
  key : Option PackedPoint
  s : Scalar
  -- Keep the public offsets with the roster, outside the challenge.
  tweaks : List Bytes

def relation (_ : Unit) (w : Witness) := decide (w.2 • generator = lift w.1)

/-- This packages the packed Schnorr check for Fork.runTrace.
    The key travels in the commitment so the fork fixes it before
    sampling the challenge. The response repeats it for extraction. -/
def protocol : SigmaProtocol ProbComp Unit Witness Commitment Scalar E Response relation where
  commit _ w := do
    let (r,k) ← rSigma.commit (lift w.1) w.2
    return ((w.1,r),k)
  respond _ w k e := pure ⟨some [],w.1,k + embed e*w.2,[]⟩
  verify _ c e z :=
    (z.roster.isSome && decide (z.key = c.1)) && rSigma.verify (lift c.1) c.2 (embed e) z.s
  sim _ := Prod.mk <$> rSigma.sim 0 <*> rSigma.sim 0
  extract e z f w := pure (z.key,(embed e - embed f)⁻¹ * (z.s-w.s))

def keys : GenerableRelation Unit Witness relation where
  gen := do
    let d ← $ᵗ Scalar
    let p := d • generator
    return ((),SchnorrCurve.encode p,d)
  gen_sound _ _ h := by
    obtain ⟨d,_,h⟩ := mem_support_bind_peel _ _ h
    obtain ⟨_,rfl⟩ := Prod.mk.inj (eq_of_mem_support_pure _ h)
    simp only [relation,decide_eq_true_eq,lift_encode]

abbrev Trace := Fork.Trace Commitment E Response Bytes
abbrev Adversary := SignatureAlg.ManagedRoNmaAdversary (inROM protocol keys Bytes)
abbrev main (a : Adversary) := Fork.runTrace protocol keys Bytes a ()
abbrev select (q : Nat) := Fork.forkPoint Commitment E Response Bytes q

def accepts (c : Commitment) (e s : Scalar) : Prop :=
  s • generator = lift c.2 + e • lift c.1

/-- The caller can choose the other keys and their order. Only
    rosters accepted by the draft can enter the fork. -/
structure Candidate (sp : Profile) (pk : Bytes) where
  keys : List Bytes
  message : Bytes
  key : PackedPoint
  nonce : PackedPoint
  s : Scalar
  member : pk ∈ keys
  built : ∃ g, roster sp keys = some g ∧ key.val = g.pk

variable {sp : Profile} {pk : Bytes}

def Candidate.target (c : Candidate sp pk) : Target :=
  ⟨c.keys,c.message,c.nonce.val ++ be 66 c.s.val⟩

/-- The byte game and the typed candidate use the same check when
    the challenge comes from the fixed profile. This statement leaves
    the distribution of challenges untouched. -/
theorem candidate_of_win {goal : Target} {a : Strategy} {history : List Reply} {scope : Scope}
    (win : goal.Wins scope sp pk a history) :
    ∃ c : Candidate sp pk, c.target = goal ∧
      accepts (some c.key,some c.nonce) (challenge sp c.key.val c.message c.nonce.val) c.s := by
  obtain ⟨g,k,r,s,made,key,sig,ok⟩ := win.equation
  exact ⟨⟨goal.keys,goal.message,k,r,s,win.1,g,made,key⟩,
    by simp only [Candidate.target,← sig],by rw [← key] at ok; exact ok⟩

theorem Candidate.wins_iff (c : Candidate sp pk) (scope : Scope)
    (a : Strategy) (history : List Reply) :
    c.target.Wins scope sp pk a history ↔
      accepts (some c.key,some c.nonce) (challenge sp c.key.val c.message c.nonce.val) c.s ∧
      ∀ g t, roster sp c.keys = some g → Released a history t c.message → ¬scope.same g t := by
  obtain ⟨g,made,key⟩ := c.built
  have check : verify sp g.pk c.message c.target.signature = true ↔
      accepts (some c.key,some c.nonce) (challenge sp c.key.val c.message c.nonce.val) c.s := by
    rw [← key]
    exact verify_valid sp c.key c.nonce c.message c.s
  constructor
  · rintro ⟨_,u,ok,valid,fresh⟩
    obtain rfl := Option.some.inj (made.symm.trans ok)
    refine ⟨check.mp valid,fun t v ht => ?_⟩
    obtain rfl := Option.some.inj (made.symm.trans ht)
    exact fresh v
  · rintro ⟨eq,fresh⟩
    exact ⟨c.member,g,made,check.mpr eq,fun t => fresh g t made⟩

abbrev World := unifSpec + (Bytes × Commitment →ₒ E)
abbrev Program (sp : Profile) (pk : Bytes) := OracleComp World (Option (Candidate sp pk))

/-- Make the final verification read even if the program never
    queried that address. The live cache handles a repeated read. -/
def wrap (p : Program sp pk) : Adversary where
  main _ := do
    match ← p with
    | none => return ((#[],(none,none),⟨none,none,0,[]⟩),∅)
    | some c =>
      let t : Commitment := (some c.key,some c.nonce)
      let _ ← OracleSpec.query (spec := World) (.inr (c.message,t))
      return ((c.message,t,⟨some c.keys,some c.key,c.s,[]⟩),∅)

def represents (p : Program sp pk) (x : Trace) : Prop :=
  ∃ c : Candidate sp pk, some c ∈ support p ∧
    x.forgery = (c.message,(some c.key,some c.nonce),⟨some c.keys,some c.key,c.s,[]⟩)

private theorem valid_output (p : Program sp pk) (x : Trace)
    (mem : x ∈ support (main (wrap p))) (valid : x.verified = true) : represents p x := by
  unfold main Fork.runTrace at mem
  obtain ⟨z,hz,rest⟩ := mem_support_bind_peel _ _ mem
  have output := mem_support_of_mem_support_simulateQ_run _ _ _ hz
  obtain rfl := eq_of_mem_support_pure _ rest
  rcases z with ⟨⟨⟨m,c,z⟩,cache⟩,table,log⟩
  obtain ⟨o,ho,done⟩ := mem_support_bind_peel _ _ output
  cases o with
  | none =>
    have h := eq_of_mem_support_pure _ done
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := h
    simp only at valid
    split at valid <;> contradiction
  | some t =>
    obtain ⟨e,_,last⟩ := mem_support_bind_peel _ _ done
    exact ⟨t,ho,congrArg Prod.fst (eq_of_mem_support_pure _ last)⟩

private def covered (st : Fork.SimState Bytes Commitment E) : Prop :=
  ∀ t, (st.1 t).isSome → t ∈ st.2

private theorem log_covers :
    (Fork.unifForward Bytes Commitment E + Fork.roImpl Bytes Commitment E).PreservesInv
      covered := by
  rintro (n | t) ⟨cache,log⟩ inv z mem
  · have eq := (Fork.mem_support_unifForward_run_iff Bytes n _ z).mp mem
    exact eq.symm ▸ inv
  · change z ∈ support ((Fork.roImpl Bytes Commitment E t).run (cache,log)) at mem
    cases h : cache t with
    | some e =>
      rw [Fork.roImpl_run_some Bytes t cache log e h] at mem
      obtain rfl := eq_of_mem_support_pure _ mem
      exact inv
    | none =>
      rw [Fork.roImpl_run_none Bytes t cache log h] at mem
      obtain ⟨e,_,rest⟩ := mem_support_bind_peel _ _ mem
      obtain rfl := eq_of_mem_support_pure _ rest
      intro u found
      by_cases same : u = t
      · simp [same]
      · rw [QueryCache.cacheQuery_of_ne _ _ same] at found
        exact List.mem_append_left _ (inv u found)

/-- The program gets q challenge calls. The wrapper uses at most
    one further call to verify its output. Even on a cache hit the
    corresponding address already has an entry in the log. -/
theorem selected_iff (p : Program sp pk) (q : Nat)
    (budget : nmaHashQueryBound Bytes p q) {x : Trace} (mem : x ∈ support (main (wrap p))) :
    (select q x).isSome = true ↔ x.verified = true := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp h
    exact Fork.verified_of_forkPoint_eq_some Bytes hi
  intro verified
  have cost : nmaHashQueryBound Bytes ((wrap p).main ()) (q+1) := by
    apply nmaHashQueryBound_bind Bytes budget
    rintro (_ | c) <;> simp [nmaHashQueryBound]
  have props : x.target ∈ x.queryLog ∧ x.queryLog.length ≤ q + 1 := by
    unfold main Fork.runTrace at mem
    obtain ⟨z,hz,rest⟩ := mem_support_bind_peel _ _ mem
    have length := Fork.queryLog_length_le_of_nmaHashQueryBound Bytes cost _ hz
    have cover := simulateQ_run_preservesInv _ covered log_covers _ _ (by simp [covered]) _ hz
    obtain rfl := eq_of_mem_support_pure _ rest
    rcases z with ⟨⟨⟨m,c,z⟩,cache⟩,table,log⟩
    refine ⟨cover (m,c) ?_,by simpa using length⟩
    change (table (m,c)).isSome = true
    simp only at verified
    split at verified
    · simp [*]
    · contradiction
  simp [select,Fork.forkPoint,verified,props.1]
  apply Nat.le_of_lt_succ
  refine lt_of_lt_of_le (List.findIdx_lt_length_of_exists ?_) props.2
  exact ⟨x.target,props.1,by simp⟩

def logged (q : Nat) (x : Trace) (log : QueryLog (Fork.wrappedSpec E)) : Prop :=
  ∀ i, select q x = some i →
    ∃ e : E, QueryLog.getQueryValue? log (.inr ()) i.val = some e ∧
      x.roCache x.target = some e ∧ accepts x.target.2 (embed e) x.forgery.2.2.s

private theorem trace_logged (a : Adversary) (q : Nat) {x : Trace} {log}
    (mem : (x,log) ∈ support (replayFirstRun (main a))) : logged q x log := by
  intro i sel
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp (Fork.forkPoint_getElem?_eq_some_target Bytes sel)
  obtain ⟨e,cache,entry⟩ := Fork.runTrace_cache_outer_lockstep protocol keys Bytes a () mem _ lt
  rw [eq] at cache
  obtain ⟨f,read,ok⟩ := Fork.exists_cached_verify_of_runTrace_verified protocol keys Bytes a ()
    mem (Fork.verified_of_forkPoint_eq_some Bytes sel)
  obtain rfl := Option.some.inj (cache.symm.trans read)
  refine ⟨e,entry,cache,?_⟩
  unfold accepts
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

def replay (a : Adversary) (q : Nat) :=
  contextFork (main a) (nmaForkBudget q) (.inr ()) (select q)

/-- Read both challenges directly from their respective oracle caches. -/
def extract (x y : Trace) : Scalar :=
  let e := (x.roCache x.target).getD 0
  let f := (y.roCache y.target).getD 0
  (embed e - embed f)⁻¹ * (x.forgery.2.2.s - y.forgery.2.2.s)

def success (out : Option (Trace × Trace)) : Prop :=
  ∃ x y e f, out = some (x,y) ∧ x.target = y.target ∧
    x.roCache x.target = some e ∧ y.roCache y.target = some f ∧ e ≠ f ∧
    accepts x.target.2 (embed e) x.forgery.2.2.s ∧ accepts y.target.2 (embed f) y.forgery.2.2.s ∧
    extract x y • generator = lift x.target.2.1

theorem replay_bound (a : Adversary) (q : Nat) :
    let ε := Pr{let x ← main a}[(select q x).isSome]
    ε * (ε / (q + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤ Pr{let out ← replay a q}[success out] := by
  intro ε
  have bound := Fork.replayForkingBound protocol keys Bytes a q () (logged q)
    (trace_logged a q) (Fork.runTrace_forkPoint_CfReachable protocol keys Bytes a q ())
  rw [Short256.challenge_cost] at bound
  refine bound.trans (prEvent_mono_of_support _ _ _ ?_)
  rintro _ mem ⟨x,y,i,l,r,rfl,hx,hy,ne,left,right⟩
  have same := Fork.runTrace_target_eq_of_mem_contextFork protocol keys Bytes a q ()
    x y i mem hx hy
  obtain ⟨e,hl,ce,he⟩ := left i hx
  obtain ⟨f,hr,cf,hf⟩ := right i hy
  have diff : e ≠ f := fun eq => ne (by rw [hl,hr,eq])
  refine ⟨x,y,e,f,rfl,same,ce,cf,diff,he,hf,?_⟩
  rw [← same] at hf
  unfold accepts at he hf
  rw [extract,ce,cf,Option.getD_some,Option.getD_some,mul_smul,sub_smul,he,hf,
    add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr (Short256.inj.ne diff))]

/-- On both sides of the fork the key comes from a real candidate
    of the program. Only the challenge address must agree. -/
theorem candidate_bound (p : Program sp pk) (q : Nat) (budget : nmaHashQueryBound Bytes p q) :
    let ε := Pr{let x ← main (wrap p)}[x.verified = true]
    ε * (ε / (q + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤
      Pr{let out ← replay (wrap p) q}[success out ∧
        ∃ x y, out = some (x,y) ∧ represents p x ∧ represents p y] := by
  intro ε
  have eq : ε = Pr{let x ← main (wrap p)}[(select q x).isSome] :=
    prEvent_congr_of_support _ _ _ fun _ mem => (selected_iff p q budget mem).symm
  rw [eq]
  refine (replay_bound (wrap p) q).trans (prEvent_mono_of_support _ _ _ ?_)
  intro out mem ok
  refine ⟨ok,?_⟩
  obtain ⟨x,y,_,_,rfl,_⟩ := ok
  obtain ⟨path,i,loc,second,_,hx,_,_,hy,rfl,rfl⟩ :=
    contextFork_success (main (wrap p)) (nmaForkBudget q) (.inr ()) (select q) mem
  have good (path : PFunctor.FreeM.Path (main (wrap p)))
      (sel : select q (PFunctor.FreeM.output _ path) = some i) :
      represents p (PFunctor.FreeM.output _ path) := by
    apply valid_output p _ _ (Fork.verified_of_forkPoint_eq_some Bytes sel)
    have reach := mem_support_replayFirstPath (main (wrap p)) path
    have image := Set.mem_image_of_mem (PFunctor.FreeM.output (main (wrap p))) reach
    rwa [← support_map,map_output_replayFirstPath] at image
  exact ⟨_,_,rfl,good path hx,good second.path hy⟩

end
end P521.Spec.Security.MuSig.AggregateFork
