import SchnorrFrontendSplice
import SchnorrEager

/-! Project the eager adapter's raw cache, typed hash cache and signing
cache onto the memoized experiment at each wire query. -/
namespace P521.Spec.SchnorrAdapter
open SchnorrCurve.Short256

open OracleComp OracleSpec SchnorrCurve SchnorrRoute Security

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

local instance : SampleableType Scalar := SampleableType.ofFintype _

abbrev FullHash := HashOracle.QueryCache

def restrictHash (h : FullHash) : HCache :=
  ⟨fun x => h (x.1.val,x.2)⟩

def restrictSign (pk : PackedPoint) (s : SignCache) : AnswerCache :=
  ⟨fun tag => s (tag.1.val,pk.val,tag.2)⟩

private theorem restrictSign_put (pk : PackedPoint) (s : SignCache) (t : Label) (a : Option Bytes) :
    restrictSign pk (s.cacheQuery (t.1.val,pk.val,t.2) a) =
      (restrictSign pk s).cacheQuery t a := by
  apply QueryCache.ext
  intro u
  by_cases eq : u = t
  · subst u; simp [restrictSign]
  · have ne : (u.1.val,pk.val,u.2) ≠ (t.1.val,pk.val,t.2) :=
      fun h => eq (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z => z.2.2) h))
    simp [restrictSign,eq,ne]

private theorem restrictHash_put (h : FullHash) (t : Hash) (c : E) :
    restrictHash (h.cacheQuery (t.1.val,t.2) c) =
      (restrictHash h).cacheQuery t c := by
  apply QueryCache.ext
  intro u
  by_cases eq : u = t
  · subst u; simp [restrictHash]
  · have ne : (u.1.val,u.2) ≠ (t.1.val,t.2) :=
      fun h => eq (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : Bytes × Option PackedPoint => z.2) h))
    simp [restrictHash,eq,ne]

theorem restrictHash_run (h : FullHash) (t : Hash) :
    (fun z => (z.1,restrictHash z.2)) <$> (HashOracle.randomOracle (t.1.val,t.2)).run h =
      ((Hash →ₒ E).randomOracle t).run (restrictHash h) := by
  rw [randomOracle.run_eq,randomOracle.run_eq,
    show restrictHash h t = h (t.1.val,t.2) from rfl]
  cases h (t.1.val,t.2) <;> simp only [map_bind,map_pure,restrictHash_put]

def eagerOracle (d : Scalar) : QueryImpl TypedWorld (StateT FullHash ProbComp) :=
  HashOracle.romImpl + (⟨fun m => simulateQ HashOracle.romImpl (signCore d m)⟩ :
    QueryImpl (Bytes →ₒ TypedSig) (StateT FullHash ProbComp))

theorem eager_coins (d : Scalar) {α : Type} (p : ProbComp α) (h : FullHash) :
    (simulateQ (eagerOracle d) (liftComp p TypedWorld)).run h =
      (fun a => (a,h)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [liftComp_bind,liftComp_query,simulateQ_bind,StateT.run_bind]
    change ((simulateQ (eagerOracle d) (liftM (TypedWorld.query (.inl (.inl q))))).run h >>= _) = _
    rw [simulateQ_spec_query,eagerOracle,QueryImpl.add_apply_inl,OracleSpec.romImpl,
      roSim.run_apply_inl,map_bind]
    erw [bind_map_left]
    exact bind_congr fun x => ih x

theorem eager_hash (d : Scalar) (m : Bytes) (r : Option PackedPoint) (h : FullHash) :
    (simulateQ (eagerOracle d) (typedHash m r)).run h =
      (HashOracle.randomOracle (m,r)).run h := by
  simp [typedHash,eagerOracle,OracleSpec.romImpl]

theorem eager_sign (d : Scalar) (m : Bytes) (h : FullHash) :
    (simulateQ (eagerOracle d) (typedSign m)).run h = (do
      let k ← $ᵗ Scalar
      let (c,h') ← (HashOracle.randomOracle (m,SchnorrCurve.encode (k • generator))).run h
      return (round d k c,h')) := by
  simp only [typedSign,HasQuery.query,simulateQ_spec_query,eagerOracle,QueryImpl.add_apply_inr,
    signCore,simulateQ_bind,StateT.run_bind,simulateQ_romImpl_liftM_run,
    bind_map_left,simulateQ_pure,StateT.run_pure,OracleSpec.romImpl]
  rfl
private theorem eager_draw_challenge (id : String) (pk : PackedPoint) (d : Scalar) (tail : Nat)
    (t : Hash) (h : FullHash) :
    (simulateQ (eagerOracle d) (rawDraw id pk tail (address id pk t))).run h = (do
      let (c,h') ← (HashOracle.randomOracle (t.1.val,t.2)).run h
      let r ← liftWithTail tail c
      return (r,h')) := by
  rw [address,rawDraw_challenge]
  simp only [simulateQ_bind,StateT.run_bind,eager_hash,eager_coins,bind_map_left,
    simulateQ_pure,StateT.run_pure,liftWithTail,bind_assoc,pure_bind]

private theorem eager_draw_other (id : String) (pk : PackedPoint) (d : Scalar) (tail : Nat)
    (x : Bytes) (off : routeHashOnly id pk x = none) (h : FullHash) :
    (simulateQ (eagerOracle d) (rawDraw id pk tail x)).run h =
      (fun r => (r,h)) <$> ($ᵗ Raw tail : ProbComp (Raw tail)) := by
  have e : drawPrefix id pk x = liftComp ($ᵗ ChallengeDraw : ProbComp ChallengeDraw) TypedWorld := by
    unfold drawPrefix
    unfold routeHashOnly at off
    cases hr : route id pk x with
    | none => rfl
    | some c => cases c <;> simp_all
  rw [rawDraw,e,SampleableType.uniformSample_prod_eq_bind]
  simp only [simulateQ_bind,StateT.run_bind,eager_coins,bind_map_left,simulateQ_map,
    StateT.run_map,Functor.map_map,map_bind,bind_pure_comp]

def adapterView {tail : Nat} (pk : PackedPoint) (s : State tail) (h : FullHash) : MemoTarget tail :=
  ⟨⟨s.raw,restrictHash h⟩,restrictSign pk s.signed⟩

def logsOnly {tail : Nat} (s : State tail) : State tail :=
  {s with raw := ∅,signed := ∅}

def observe {tail : Nat} {α : Type} (pk : PackedPoint) (z : (α × State tail) × FullHash) :
    (α × State tail) × MemoTarget tail := ((z.1.1,logsOnly z.1.2),adapterView pk z.1.2 z.2)

private theorem fill_run (id : String) (pk : PackedPoint) (tail : Nat) (x : Bytes) (s : State tail) :
    (fillRaw id pk tail x).run s =
      match s.raw x with
      | some y => pure (y,s)
      | none => (do
        let r ← rawDraw id pk tail x
        return (r,{s with raw := s.raw.cacheQuery x r})) := rfl

private theorem eager_fill (id : String) (pk : PackedPoint) (d : Scalar) {tail : Nat}
    (x : Bytes) (s : State tail) (h : FullHash)
    (law : (adapterView pk s h).pubState.law id pk) :
    observe pk <$>
        (simulateQ (eagerOracle d) ((fillRaw id pk tail x).run s)).run h =
      (fun z => ((z.1,logsOnly s),z.2)) <$>
        (mixedTarget id pk d (.inl (.inr x))).run (adapterView pk s h) := by
  unfold observe
  rw [fill_run]
  change _ = (fun z => ((z.1,logsOnly s),z.2)) <$> ((fun z => (z.1,MemoTarget.mk z.2
    (restrictSign pk s.signed))) <$> ((liftedRouter id pk x).run ⟨s.raw,restrictHash h⟩))
  have router : (liftedRouter (tail := tail) id pk x).run ⟨s.raw,restrictHash h⟩ =
      match routeHashOnly id pk x with
      | none => (fun z => (z.1,Shadow.mk z.2 (restrictHash h))) <$> ((Bytes →ₒ Raw tail).randomOracle x).run s.raw
      | some t => (fun z => (z.1.2,z.2)) <$> completed id pk t ⟨s.raw,restrictHash h⟩ := rfl
  rw [router]
  cases hr : routeHashOnly id pk x with
  | none =>
    simp only [logsOnly,adapterView,randomOracle.run_eq]
    cases hx : s.raw x with
    | some r => simp only [simulateQ_pure,StateT.run_pure,map_pure]
    | none =>
      simp only [simulateQ_bind,StateT.run_bind,eager_draw_other id pk d tail x hr,
        bind_map_left,simulateQ_pure,StateT.run_pure,map_bind,map_pure]
  | some t =>
    have addr := routeHashOnly_sound hr
    subst x
    simp only [logsOnly,adapterView,completed]
    have cache : restrictHash h t = (s.raw (address id pk t)).map (fun x => first32 x.1) :=
      law t
    cases hx : s.raw (address id pk t) with
    | some r =>
      rw [randomOracle.run_eq,cache,hx,Option.map_some]
      simp only [pure_bind,simulateQ_pure,StateT.run_pure,map_pure]
    | none =>
      rw [← restrictHash_run]
      simp only [simulateQ_bind,StateT.run_bind,eager_draw_challenge,bind_map_left,bind_assoc,
        pure_bind,simulateQ_pure,StateT.run_pure,map_bind,map_pure]

private theorem eager_complete (id : String) (pk : PackedPoint) (d : Scalar) {tail : Nat}
    (t : Hash) (s : State tail) (h : FullHash) :
    (do
      let (c,h') ← (HashOracle.randomOracle (t.1.val,t.2)).run h
      let ((x,s'),h'') ←
        (simulateQ (eagerOracle d) ((fillRaw id pk tail (address id pk t)).run s)).run h'
      return (((c,x),logsOnly s'),adapterView pk s' h'')) =
    (fun z => ((z.1,logsOnly s),MemoTarget.mk z.2 (restrictSign pk s.signed))) <$>
      completed id pk t (adapterView pk s h).pubState := by
  rw [fill_run,completed]
  simp only [logsOnly,adapterView,← restrictHash_run,bind_map_left,map_bind]
  cases hx : s.raw (address id pk t) with
  | some r => simp only [simulateQ_pure,StateT.run_pure,pure_bind,map_pure]
  | none =>
    simp only [simulateQ_bind,StateT.run_bind,eager_draw_challenge,simulateQ_pure,
      StateT.run_pure,bind_assoc,pure_bind,map_bind,map_pure]
    rw [randomOracle.run_eq]
    cases e : h (t.1.val,t.2) <;>
      simp only [bind_assoc,pure_bind,randomOracle.run_eq,e,QueryCache.cacheQuery_self]

private def eagerMiss (id : String) (pk : PackedPoint) {tail : Nat} (t : Label)
    (s : State tail) : OracleComp TypedWorld (Option Bytes × State tail) := do
  let r ← typedSign t.2.val
  let (_,s') ← (fillRaw id pk tail (address id pk (t.2,r.1))).run s
  let sig := pack r
  return (sig,{s' with signed := s'.signed.cacheQuery (t.1.val,pk.val,t.2) sig})

private theorem eager_miss (id : String) (pk : PackedPoint) (d : Scalar) {tail : Nat}
    (t : Label) (s : State tail) (h : FullHash)
    (miss : s.signed (t.1.val,pk.val,t.2) = none) :
    observe pk <$>
        (simulateQ (eagerOracle d) (eagerMiss id pk t s)).run h =
      (fun z => ((z.1,logsOnly s),z.2)) <$> memoStep id pk d t (adapterView pk s h) := by
  unfold observe
  have empty : (adapterView pk s h).memo t = none := miss
  simp only [eagerMiss,simulateQ_bind,StateT.run_bind,eager_sign,simulateQ_pure,StateT.run_pure,
    map_bind,map_pure,bind_assoc,pure_bind,memoStep,empty]
  apply bind_congr
  intro k
  have comp := eager_complete id pk d (challengeKey t k) s h
  have e := congrArg (fun p => (fun z : ((E × Raw tail) × State tail) × MemoTarget tail =>
      let sig := pack (round d k z.1.1.1)
      ((sig,z.1.2),MemoTarget.mk z.2.pubState (z.2.memo.cacheQuery t sig))) <$> p) comp
  simp only [map_bind,map_pure,Functor.map_map,adapterView] at e
  simp only [logsOnly,adapterView,restrictSign_put,bind_pure_comp] at e ⊢
  exact e

private def answer (id : String) (pk : PackedPoint) {tail : Nat} (ask : WireSign)
    (m : Mask) (s : State tail) : OracleComp TypedWorld (Option Bytes × State tail) :=
  let next := recordSign s ask m.val
  match s.signed (m.val,pk.val,ask.2) with
  | some sig => pure (sig,next)
  | none => eagerMiss id pk (m,ask.2) next

private theorem answer_step (id : String) (pk : PackedPoint) (d : Scalar) {tail : Nat}
    (ask : WireSign) (m : Mask) (s : State tail) (h : FullHash) :
    observe pk <$> (simulateQ (eagerOracle d) (answer id pk ask m s)).run h =
      (fun z => ((z.1,recordSign (logsOnly s) ask m.val),z.2)) <$>
        memoStep id pk d (m,ask.2) (adapterView pk s h) := by
  unfold answer
  cases hc : s.signed (m.val,pk.val,ask.2) with
  | some a =>
    have hit : (adapterView pk s h).memo (m,ask.2) = some a := hc
    simp only [memoStep,hit,simulateQ_pure,StateT.run_pure,map_pure]
    rfl
  | none => exact eager_miss id pk d (m,ask.2) (recordSign s ask m.val) h hc

private theorem runSign_eager_eq (id : String) (pk : PackedPoint) {tail : Nat} (ask : WireSign)
    (s : State tail) :
    (runSignEager id pk tail ask).run s = (do
      let (u,s') ← (fillRaw id pk tail (encodeCell id pk (.inl ask.1))).run s
      answer id pk ask (boundedMask u) s') := by
  have aux : readAux id pk tail ask.1 s =
      (fun z => (rawPrefix z.1 66,z.2)) <$> (fillRaw id pk tail (encodeCell id pk (.inl ask.1))).run s := by
    change (readAux id pk tail ask.1).run s = _
    rw [readAux,StateT.run_map]
  simp only [runSignEager,StateT.run,aux,bind_map_left,answer,eagerMiss,address]
  apply bind_congr
  intro z
  simp only [boundedMask]
  cases z.2.signed (rawPrefix z.1 66,pk.val,ask.2) <;> rfl

private theorem eager_step (id : String) (pk : PackedPoint) (d : Scalar) {tail : Nat}
    (q : (Wire tail).Domain) (s : State tail) (h : FullHash)
    (law : (adapterView pk s h).pubState.law id pk) :
    observe pk <$> (simulateQ (eagerOracle d) ((eagerImpl id pk tail q).run s)).run h =
      (simulateQ (mixedTarget id pk d) ((memoFrontend id pk tail q).run (logsOnly s))).run
        (adapterView pk s h) := by
  rcases q with ((i | ⟨x,w⟩) | ask)
  · simp [eagerImpl,impl,memoFrontend,eagerOracle,OracleSpec.romImpl,mixedTarget,
      observe,Functor.map_map]
    have coin : (unifFwdImpl HashOracle i).run h = (fun a => (a,h)) <$> ($[0..i] : ProbComp (Fin (i+1))) := by
      exact roSim.run_apply_inl HashOracle.randomOracle i h
    rw [coin,Functor.map_map]
    rfl
  · have r : (runRaw id pk tail (x,w)).run s = (do
        let (u,s') ← (fillRaw id pk tail x).run s
        return (rawPrefix u w.val,{s' with rawLog := x :: s'.rawLog})) := rfl
    change observe pk <$> (simulateQ (eagerOracle d) ((runRaw id pk tail (x,w)).run s)).run h =
      (simulateQ (mixedTarget id pk d) (do
        let u ← askFull (tail := tail) x
        return (rawPrefix u w.val,{logsOnly s with rawLog := x :: s.rawLog}))).run _
    rw [r]
    simp only [simulateQ_bind,simulateQ_pure,StateT.run_bind,StateT.run_pure,
      askFull,HasQuery.query,simulateQ_spec_query,map_bind,map_pure]
    simp only [bind_pure_comp]
    have out := congrArg (fun p => (fun z : (Raw tail × State tail) × MemoTarget tail =>
      ((rawPrefix z.1.1 w.val,{z.1.2 with rawLog := x :: z.1.2.rawLog}),z.2)) <$> p)
      (eager_fill id pk d x s h law)
    simp only [Functor.map_map] at out
    exact out
  · change observe pk <$> (simulateQ (eagerOracle d) ((runSignEager id pk tail ask).run s)).run h =
      (simulateQ (mixedTarget id pk d) (do
        let u ← askFull (tail := tail) (encodeCell id pk (.inl ask.1))
        let a ← askMemo (tail := tail) (boundedMask u,ask.2)
        return (a,recordSign (logsOnly s) ask (boundedMask u).val))).run _
    rw [runSign_eager_eq]
    simp only [simulateQ_bind,simulateQ_pure,StateT.run_bind,StateT.run_pure,
      askFull,askMemo,HasQuery.query,simulateQ_spec_query,map_bind,answer_step]
    simp only [bind_pure_comp]
    let f := fun z : (Raw tail × State tail) × MemoTarget tail =>
      (fun w => ((w.1,recordSign z.1.2 ask (boundedMask z.1.1).val),w.2)) <$>
        memoStep id pk d (boundedMask z.1.1,ask.2) z.2
    have out := congrArg (fun p => p >>= f)
      (eager_fill id pk d (encodeCell id pk (.inl ask.1)) s h law)
    simp only [bind_map_left] at out
    exact out

theorem target_preserves (id : String) (pk : PackedPoint) (d : Scalar) {tail : Nat} :
    QueryImpl.PreservesInv (mixedTarget (tail := tail) id pk d)
      (fun s => s.pubState.law id pk) := by
  intro q s law z hz
  rcases q with ((i | x) | t)
  · simp only [mixedTarget,QueryImpl.mk_apply,StateT.run] at hz
    obtain ⟨_,_,rfl⟩ := mem_support_map_peel _ _ hz
    exact law
  · simp only [mixedTarget,QueryImpl.mk_apply,StateT.run] at hz
    obtain ⟨u,hu,rfl⟩ := mem_support_map_peel _ _ hz
    exact router_preserves id pk x s.pubState law u hu
  · change z ∈ support (memoStep id pk d t s) at hz
    unfold memoStep at hz
    cases e : s.memo t with
    | some a =>
      simp only [e] at hz
      rw [eq_of_mem_support_pure _ hz]
      exact law
    | none =>
      simp only [e] at hz
      obtain ⟨k,_,hz⟩ := mem_support_bind_peel _ _ hz
      obtain ⟨w,hw,hz⟩ := mem_support_bind_peel _ _ hz
      rw [eq_of_mem_support_pure _ hz]
      exact (completed_preserve id pk _ _ law w hw).1

theorem memo_eager_run (id : String) (pk : PackedPoint) (d : Scalar) {tail : Nat}
    {α : Type} (p : OracleComp (Wire tail) α) (s : State tail) (h : FullHash)
    (law : (adapterView pk s h).pubState.law id pk) :
    observe pk <$> (simulateQ (eagerOracle d) ((simulateQ (eagerImpl id pk tail) p).run s)).run h =
      (simulateQ (mixedTarget id pk d)
        ((simulateQ (memoFrontend id pk tail) p).run (logsOnly s))).run (adapterView pk s h) := by
  induction p using OracleComp.inductionOn generalizing s h with
  | pure x => simp [observe]
  | query_bind q k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,map_bind]
    rw [← eager_step id pk d q s h law,bind_map_left]
    apply bind_congr_of_forall_mem_support
    intro z hz
    have seen : observe pk z ∈ support
        ((simulateQ (mixedTarget id pk d)
          ((memoFrontend id pk tail q).run (logsOnly s))).run (adapterView pk s h)) := by
      rw [← eager_step id pk d q s h law,support_map]
      exact ⟨z,hz,rfl⟩
    have inv := simulateQ_run_preservesInv (mixedTarget (tail := tail) id pk d)
      (fun s => s.pubState.law id pk) (target_preserves id pk d) _ _ law _ seen
    exact ih z.1.1 z.1.2 z.2 inv

end
end P521.Spec.SchnorrAdapter
