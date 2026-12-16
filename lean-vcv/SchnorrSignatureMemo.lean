import SchnorrChallengeCoupling
import SchnorrPrivateRelabel

/-! Once private nonce addresses have been reindexed by public tags,
    memoizing the byte signature is exactly equivalent to memoizing
    the nonce and recomputing against the stable challenge table. -/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrCurve SchnorrRoute

noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

local instance memoScalarSampler : SampleableType Scalar := SampleableType.ofFintype _

abbrev NonceCache := (Label →ₒ Scalar).QueryCache
abbrev AnswerCache := (Label →ₒ Option Bytes).QueryCache

def challengeKey (tag : Label) (k : Scalar) : Hash :=
  (tag.2,SchnorrCurve.encode (k • generator))

structure MemoSource (tail : Nat) where
  pubState : Shadow tail
  privateNonce : NonceCache

def MemoSource.law {tail : Nat} (id : String) (pk : PackedPoint) (s : MemoSource tail) : Prop :=
  s.pubState.law id pk ∧ ∀ tag k, s.privateNonce tag = some k →
    (s.pubState.scalar (challengeKey tag k)).isSome = true

def MemoSource.answers {tail : Nat} (d : Scalar) (s : MemoSource tail) : AnswerCache :=
  ⟨fun tag => do
    let k ← s.privateNonce tag
    let c ← s.pubState.scalar (challengeKey tag k)
    return pack (round d k c)⟩

def sourceStep {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) (tag : Label)
    (s : MemoSource tail) : ProbComp (Option Bytes × MemoSource tail) := do
  let (k,cached) ← ((Label →ₒ Scalar).randomOracle tag).run s.privateNonce
  let z ← completed id pk (challengeKey tag k) s.pubState
  return (pack (round d k z.1.1),⟨z.2,cached⟩)

structure MemoTarget (tail : Nat) where
  pubState : Shadow tail
  memo : AnswerCache

def view {tail : Nat} (d : Scalar) (s : MemoSource tail) : MemoTarget tail :=
  ⟨s.pubState,s.answers d⟩

def memoStep {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) (tag : Label)
    (s : MemoTarget tail) : ProbComp (Option Bytes × MemoTarget tail) :=
  match s.memo tag with
  | some sig => pure (sig,s)
  | none => do
    let k ← $ᵗ Scalar
    let z ← completed id pk (challengeKey tag k) s.pubState
    let sig := pack (round d k z.1.1)
    return (sig,⟨z.2,s.memo.cacheQuery tag sig⟩)

private theorem completed_scalar_cache {tail : Nat} (id : String) (pk : PackedPoint)
    (h : Hash) (s : Shadow tail) (y : (Scalar × Raw tail) × Shadow tail)
    (hy : y ∈ support (completed id pk h s)) :
    y.2.scalar h = some y.1.1 ∧
      ∀ z, z ≠ h → y.2.scalar z = s.scalar z := by
  unfold completed at hy
  rw [randomOracle.run_eq] at hy
  cases a : s.scalar h <;> cases b : s.bytes (address id pk h)
  · simp only [a,b,bind_assoc,pure_bind] at hy
    obtain ⟨c,_,hy⟩ := mem_support_bind_peel _ _ hy
    obtain ⟨x,_,hy⟩ := mem_support_bind_peel _ _ hy
    rw [eq_of_mem_support_pure _ hy]
    exact ⟨QueryCache.cacheQuery_self _ _ _,fun _ ne => QueryCache.cacheQuery_of_ne _ _ ne⟩
  · simp only [a,b,bind_assoc,pure_bind] at hy
    obtain ⟨c,_,hy⟩ := mem_support_bind_peel _ _ hy
    rw [eq_of_mem_support_pure _ hy]
    exact ⟨QueryCache.cacheQuery_self _ _ _,fun _ ne => QueryCache.cacheQuery_of_ne _ _ ne⟩
  · simp only [a,b,pure_bind] at hy
    obtain ⟨x,_,hy⟩ := mem_support_bind_peel _ _ hy
    rw [eq_of_mem_support_pure _ hy]
    exact ⟨a,fun _ _ => rfl⟩
  · simp only [a,b,pure_bind] at hy
    rw [eq_of_mem_support_pure _ hy]
    exact ⟨a,fun _ _ => rfl⟩

private theorem completed_stable {tail : Nat} (id : String) (pk : PackedPoint)
    (h : Hash) (s : Shadow tail) (y : (Scalar × Raw tail) × Shadow tail)
    (hy : y ∈ support (completed id pk h s)) (t : Hash) (c : Scalar)
    (hit : s.scalar t = some c) :
    y.2.scalar t = some c := by
  by_cases same : t = h
  · subst t
    unfold completed at hy
    rw [randomOracle.run_eq,hit,pure_bind] at hy
    cases hb : s.bytes (address id pk h) with
    | none =>
      simp only [hb] at hy
      obtain ⟨x,_,hy⟩ := mem_support_bind_peel _ _ hy
      rw [eq_of_mem_support_pure _ hy]
      exact hit
    | some y' =>
      simp only [hb] at hy
      rw [eq_of_mem_support_pure _ hy]
      exact hit
  · rw [(completed_scalar_cache id pk h s y hy).2 _ same,hit]

private theorem update_answers {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar)
    (tag : Label) (s : MemoSource tail) (law : s.law id pk) (k : Scalar)
    (z : (Scalar × Raw tail) × Shadow tail) (hz : z ∈ support (completed id pk (challengeKey tag k) s.pubState)) :
    (MemoSource.answers d ⟨z.2,s.privateNonce.cacheQuery tag k⟩) =
      (s.answers d).cacheQuery tag (pack (round d k z.1.1)) := by
  have ⟨h,other⟩ := completed_scalar_cache id pk _ s.pubState z hz
  apply QueryCache.ext
  intro t
  by_cases eq : t = tag
  · subst t
    rw [QueryCache.cacheQuery_self]
    change (do
      let l ← (s.privateNonce.cacheQuery tag k) tag
      let c ← z.2.scalar (challengeKey tag l)
      return pack (round d l c)) = _
    rw [QueryCache.cacheQuery_self]
    simp [h]
  · rw [QueryCache.cacheQuery_of_ne _ _ eq]
    change (do
      let l ← (s.privateNonce.cacheQuery tag k) t
      let c ← z.2.scalar (challengeKey t l)
      return pack (round d l c)) = _
    rw [show (s.privateNonce.cacheQuery tag k) t = s.privateNonce t from QueryCache.cacheQuery_of_ne _ _ eq]
    cases ht : s.privateNonce t with
    | none => simp [MemoSource.answers,ht]
    | some l =>
      have sound := law.2 t l ht
      change (Option.isSome (s.pubState.scalar (challengeKey t l))) = true at sound
      obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp sound
      have same := completed_stable id pk _ s.pubState z hz (challengeKey t l) c hc
      simp [MemoSource.answers,ht,hc,same]

private theorem completed_cached {tail : Nat} (id : String) (pk : PackedPoint)
    (h : Hash) (s : Shadow tail) (law : s.law id pk) (c : Scalar) (hit : s.scalar h = some c) :
    ∃ x : Raw tail, completed id pk h s = pure ((c,x),s) := by
  have hv := law h
  rw [hit] at hv
  cases hx : s.bytes (address id pk h) with
  | none => simp [hx] at hv
  | some x =>
    refine ⟨x,?_⟩
    unfold completed
    rw [randomOracle.run_eq,hit,pure_bind]
    simp [hx]

theorem memo_step_exact {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) (tag : Label)
    (s : MemoSource tail) (law : s.law id pk) :
    (fun z => (z.1,view d z.2)) <$> sourceStep id pk d tag s =ᵈ memoStep id pk d tag (view d s) := by
  unfold sourceStep memoStep
  rw [randomOracle.run_eq]
  cases ht : s.privateNonce tag with
  | some k =>
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (law.2 tag k ht)
    obtain ⟨x,hx⟩ := completed_cached id pk _ s.pubState law.1 c hc
    have memo : (view d s).memo tag = some (pack (round d k c)) := by
      simp [view,MemoSource.answers,ht,hc]
    simp only [memo,pure_bind,hx,map_pure]
    exact EvalDistEq.rfl
  | none =>
    have memo : (view d s).memo tag = none := by simp [view,MemoSource.answers,ht]
    simp only [memo,bind_assoc,pure_bind,map_bind,map_pure]
    let : MeasurableSpace (Option Bytes × MemoTarget tail) := ⊤
    apply EvalDistEq.of_evalDist_eq
    refine evalDist_bind_congr_of_support _ _ _ fun k _ => ?_
    refine evalDist_bind_congr_of_support _ _ _ fun z hz => ?_
    rw [view, update_answers id pk d tag s law k z hz]
    rfl

private theorem memo_step_preserves {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar)
    (tag : Label) (s : MemoSource tail) (law : s.law id pk)
    (z : Option Bytes × MemoSource tail) (hz : z ∈ support (sourceStep id pk d tag s)) :
    z.2.law id pk := by
  unfold sourceStep at hz
  rw [randomOracle.run_eq] at hz
  cases ht : s.privateNonce tag with
  | some k =>
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (law.2 tag k ht)
    obtain ⟨x,hx⟩ := completed_cached id pk _ s.pubState law.1 c hc
    simp only [ht,pure_bind,hx] at hz
    rw [eq_of_mem_support_pure _ hz]
    exact law
  | none =>
    simp only [ht,bind_assoc,pure_bind] at hz
    obtain ⟨k,_,hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨result,hr,hz⟩ := mem_support_bind_peel _ _ hz
    rw [eq_of_mem_support_pure _ hz]
    refine ⟨(completed_preserve id pk _ s.pubState law.1 result hr).1,?_⟩
    intro t l hs
    change (s.privateNonce.cacheQuery tag k) t = some l at hs
    by_cases eq : t = tag
    · subst t
      rw [QueryCache.cacheQuery_self,Option.some.injEq] at hs
      rw [← hs,(completed_scalar_cache id pk _ s.pubState result hr).1]
      rfl
    · rw [QueryCache.cacheQuery_of_ne _ _ eq] at hs
      obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (law.2 t l hs)
      rw [completed_stable id pk _ s.pubState result hr _ c hc]
      rfl

-- A computation may call the signer adaptively with the exact public tag.
theorem memo_run_exact {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) {α : Type}
    (p : OracleComp (Label →ₒ Option Bytes) α) (s : MemoSource tail) (law : s.law id pk) :
    (fun z => (z.1,view d z.2)) <$> (simulateQ
      (⟨sourceStep id pk d⟩ : QueryImpl (Label →ₒ Option Bytes) (StateT (MemoSource tail) ProbComp))
      p).run s =ᵈ
      (simulateQ (⟨memoStep id pk d⟩ : QueryImpl (Label →ₒ Option Bytes)
        (StateT (MemoTarget tail) ProbComp)) p).run (view d s) := by
  let source : QueryImpl (Label →ₒ Option Bytes) (StateT (MemoSource tail) ProbComp) :=
    ⟨sourceStep id pk d⟩
  let target : QueryImpl (Label →ₒ Option Bytes) (StateT (MemoTarget tail) ProbComp) :=
    ⟨memoStep id pk d⟩
  have step : QueryImpl.IntertwinesOn (MemoSource.law id pk) (fun s => pure (view d s)) source target := by
    apply QueryImpl.IntertwinesOn.of_evalDistEq
    intro t s hs
    simpa only [source,target,QueryImpl.mk_apply,StateT.run,pure_bind,map_pure,bind_pure_comp,Function.comp_def]
      using memo_step_exact id pk d t s hs
  let : MeasurableSpace (α × MemoTarget tail) := ⊤
  apply EvalDistEq.of_evalDist_eq
  simpa only [source,target,pure_bind,map_pure,bind_pure_comp,Function.comp_def,Prod.mk.eta,id_map',bind_pure] using
    step.evalDist_simulateQ_run (memo_step_preserves id pk d) p s law (fun z t => pure (z,t))

abbrev Mixed (tail : Nat) := (unifSpec + (Bytes →ₒ Raw tail)) + (Label →ₒ Option Bytes)

def mixedSource {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) :
    QueryImpl (Mixed tail) (StateT (MemoSource tail) ProbComp) where
  toFun
  | .inl (.inl n) => fun s => (fun c => (c,s)) <$> ($[0..n] : ProbComp (Fin (n+1)))
  | .inl (.inr x) => fun s => (fun z => (z.1,{s with pubState := z.2})) <$>
      (liftedRouter id pk x).run s.pubState
  | .inr tag => sourceStep id pk d tag

def mixedTarget {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) :
    QueryImpl (Mixed tail) (StateT (MemoTarget tail) ProbComp) where
  toFun
  | .inl (.inl n) => fun s => (fun c => (c,s)) <$> ($[0..n] : ProbComp (Fin (n+1)))
  | .inl (.inr x) => fun s => (fun z => (z.1,{s with pubState := z.2})) <$>
      (liftedRouter id pk x).run s.pubState
  | .inr tag => memoStep id pk d tag

private theorem router_keeps_scalar {tail : Nat} (id : String) (pk : PackedPoint) (x : Bytes)
    (s : Shadow tail) (z : Raw tail × Shadow tail)
    (hz : z ∈ support ((liftedRouter id pk x).run s))
    (t : Hash) (c : Scalar) (hc : s.scalar t = some c) :
    z.2.scalar t = some c := by
  cases hr : routeHashOnly id pk x with
  | none =>
    simp only [liftedRouter,QueryImpl.mk_apply,StateT.run,hr] at hz
    obtain ⟨w,_,rfl⟩ := mem_support_map_peel _ _ hz
    exact hc
  | some h =>
    simp only [liftedRouter,QueryImpl.mk_apply,StateT.run,hr] at hz
    obtain ⟨w,hw,rfl⟩ := mem_support_map_peel _ _ hz
    exact completed_stable id pk h s w hw t c hc

private theorem raw_view_stable {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) (x : Bytes)
    (s : MemoSource tail) (law : s.law id pk) (z : Raw tail × Shadow tail)
    (hz : z ∈ support ((liftedRouter id pk x).run s.pubState)) :
    (view d {s with pubState := z.2}).memo = (view d s).memo := by
  apply QueryCache.ext
  intro tag
  change (MemoSource.answers d ⟨z.2,s.privateNonce⟩) tag = s.answers d tag
  cases hk : s.privateNonce tag with
  | none => simp [MemoSource.answers,hk]
  | some k =>
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (law.2 tag k hk)
    have same := router_keeps_scalar id pk x s.pubState z hz _ _ hc
    simp [MemoSource.answers,hk,hc,same]

private theorem mixed_step {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar)
    (q : (Mixed tail).Domain) (s : MemoSource tail) (law : s.law id pk) :
    (fun z => (z.1,view d z.2)) <$> ((mixedSource id pk d) q).run s =ᵈ
      ((mixedTarget id pk d) q).run (view d s) := by
  rcases q with ((n | x) | tag)
  · simp only [mixedSource,mixedTarget,QueryImpl.mk_apply,StateT.run,Functor.map_map]
    exact EvalDistEq.rfl
  · simp only [mixedSource,mixedTarget,QueryImpl.mk_apply,StateT.run,Functor.map_map]
    let : MeasurableSpace (Raw tail × MemoTarget tail) := ⊤
    let action := (liftedRouter id pk x).run s.pubState
    change (fun z : Raw tail × Shadow tail => (z.1,view d ⟨z.2,s.privateNonce⟩)) <$> action =ᵈ
        (fun z : Raw tail × Shadow tail => (z.1,⟨z.2,(view d s).memo⟩)) <$> action
    apply EvalDistEq.of_evalDist_eq
    simp only [map_eq_bind_pure_comp]
    apply evalDist_bind_congr_of_support
    intro z hz
    have e := raw_view_stable id pk d x s law z hz
    have he : view d ⟨z.2,s.privateNonce⟩ = (⟨z.2,(view d s).memo⟩ : MemoTarget tail) :=
      congrArg (MemoTarget.mk z.2) e
    simp only [Function.comp_def,he]
  · exact memo_step_exact id pk d tag s law

private theorem mixed_preserves {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) :
    QueryImpl.PreservesInv (mixedSource (tail := tail) id pk d) (MemoSource.law id pk) := by
  intro q s law z hz
  rcases q with ((n | x) | tag)
  · simp only [mixedSource,QueryImpl.mk_apply,StateT.run] at hz
    obtain ⟨u,_,rfl⟩ := mem_support_map_peel _ _ hz
    exact law
  · simp only [mixedSource,QueryImpl.mk_apply,StateT.run] at hz
    obtain ⟨u,hu,rfl⟩ := mem_support_map_peel _ _ hz
    refine ⟨router_preserves id pk x s.pubState law.1 u hu,?_⟩
    intro t k h
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (law.2 t k h)
    exact Option.isSome_iff_exists.mpr ⟨c,router_keeps_scalar id pk x s.pubState u hu _ _ hc⟩
  · exact memo_step_preserves id pk d tag s law z hz

theorem mixed_run_exact {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) {α : Type}
    (program : OracleComp (Mixed tail) α) (s : MemoSource tail) (law : s.law id pk) :
    (fun z => (z.1,view d z.2)) <$> (simulateQ (mixedSource id pk d) program).run s =ᵈ
      (simulateQ (mixedTarget id pk d) program).run (view d s) := by
  have steps : QueryImpl.IntertwinesOn (MemoSource.law id pk) (fun s => pure (view d s))
      (mixedSource (tail := tail) id pk d) (mixedTarget id pk d) := by
    apply QueryImpl.IntertwinesOn.of_evalDistEq
    intro q before law'
    simpa only [pure_bind,map_pure,bind_pure_comp,Function.comp_def] using mixed_step id pk d q before law'
  let : MeasurableSpace (α × MemoTarget tail) := ⊤
  apply EvalDistEq.of_evalDist_eq
  simpa only [pure_bind,map_pure,bind_pure_comp,Function.comp_def,Prod.mk.eta,id_map',bind_pure] using
    steps.evalDist_simulateQ_run (mixed_preserves id pk d) program s law (fun a t => pure (a,t))

end
end P521.Spec.SchnorrAdapter
