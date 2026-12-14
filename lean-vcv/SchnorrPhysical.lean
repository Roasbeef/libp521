import SchnorrSignatureMemo

/-! Transport the split reweighted prefix machine to the scalar
    challenge/nonce machine before replacing the latter's sign cache
    by completed signatures. -/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrCurve SchnorrRoute Security

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

local instance physicalScalarSampler : SampleableType Scalar := SampleableType.ofFintype _

abbrev PrivateRaw (tail : Nat) := (Label →ₒ Raw tail).QueryCache

structure RoleState (tail : Nat) where
  pubBytes : RawCache tail
  privBytes : PrivateRaw tail

def canonicalShadow {tail : Nat} (id : String) (pk : PackedPoint) (c : RawCache tail) : Shadow tail :=
  ⟨c,⟨fun h => (c (address id pk h)).map (fun r => reducedChallenge r.1)⟩⟩

theorem canonical_law {tail : Nat} (id : String) (pk : PackedPoint) (c : RawCache tail) :
    (canonicalShadow id pk c).law id pk := fun _ => rfl

theorem canonical_of_law {tail : Nat} (id : String) (pk : PackedPoint) (s : Shadow tail)
    (h : s.law id pk) : canonicalShadow id pk s.bytes = s := by
  cases s with
  | mk bytes scalar =>
    have equal : (canonicalShadow id pk bytes).scalar = scalar := by
      apply QueryCache.ext; intro t; exact (h t).symm
    change (⟨bytes,(canonicalShadow id pk bytes).scalar⟩ : Shadow tail) = ⟨bytes,scalar⟩
    rw [equal]

def nonceView {tail : Nat} (c : PrivateRaw tail) : NonceCache :=
  ⟨fun t => (c t).map (fun r => reducedChallenge r.1)⟩

private theorem nonceView_add {tail : Nat} (s : PrivateRaw tail) (tag : Label) (r : Raw tail) :
    nonceView (s.cacheQuery tag r) = (nonceView s).cacheQuery tag (reducedChallenge r.1) := by
  apply QueryCache.ext
  intro t
  by_cases h : t = tag
  · subst t; rw [QueryCache.cacheQuery_self]
    change ((s.cacheQuery tag r) tag).map _ = _
    rw [QueryCache.cacheQuery_self]
    rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ h]
    change ((s.cacheQuery tag r) t).map _ = _
    rw [show (s.cacheQuery tag r) t = s t from QueryCache.cacheQuery_of_ne _ _ h]
    rfl

def roleView {tail : Nat} (id : String) (pk : PackedPoint) (s : RoleState tail) : MemoSource tail :=
  ⟨canonicalShadow id pk s.pubBytes, nonceView s.privBytes⟩

def rolePublic {tail : Nat} (id : String) (pk : PackedPoint) (x : Bytes) (s : RoleState tail) :
    ProbComp (Raw tail × RoleState tail) :=
  (fun z => (z.1,⟨z.2,s.privBytes⟩)) <$> (physicalRouter id pk x).run s.pubBytes

def rolePrivate {tail : Nat} (tag : Label) (s : RoleState tail) :
    ProbComp (Raw tail × RoleState tail) :=
  (fun z => (z.1,⟨s.pubBytes,z.2⟩)) <$>
    ((liftRawImpl tail (fun _ : Label => true)).withCaching tag).run s.privBytes

theorem rolePrivate_view_nonce {tail : Nat} (tag : Label) (s : PrivateRaw tail) :
    (fun z => (reducedChallenge z.1.1,nonceView z.2)) <$>
      ((liftRawImpl tail (fun _ : Label => true)).withCaching tag).run s =ᵈ
      ((Label →ₒ Scalar).randomOracle tag).run (nonceView s) := by
  rw [randomOracle.run_eq]
  have e : nonceView s tag = (s tag).map (fun r => reducedChallenge r.1) := rfl
  rw [e]
  cases h : s tag with
  | none =>
    rw [QueryImpl.withCaching_run_none _ h]
    simp only [liftRawImpl,QueryImpl.mk_apply,ite_true,Functor.map_map,
      bind_pure_comp,Option.map_none,nonceView_add]
    let observer : Scalar → Scalar × NonceCache := fun k => (k,(nonceView s).cacheQuery tag k)
    have coupled := (reduce_liftRaw tail).map observer
    simpa only [observer,Functor.map_map,Function.comp_def] using coupled
  | some r =>
    rw [QueryImpl.withCaching_run_some _ h]
    simp only [Option.map_some,map_pure]
    exact EvalDistEq.rfl

private theorem map_fixed {α : Type} (p : ProbComp α) (f : α → α)
    (h : ∀ a ∈ support p, f a = a) : f <$> p =ᵈ p := by
  let : MeasurableSpace α := ⊤
  apply EvalDistEq.of_evalDist_eq
  rw [map_eq_bind_pure_comp]
  conv_rhs => rw [← bind_pure p]
  apply evalDist_bind_congr_of_support
  intro a ha
  rw [Function.comp_apply,h a ha]

theorem physical_canonical {tail : Nat} (id : String) (pk : PackedPoint)
    (x : Bytes) (c : RawCache tail) :
    (fun z => (z.1,canonicalShadow id pk z.2)) <$> (physicalRouter id pk x).run c =ᵈ
      (liftedRouter id pk x).run (canonicalShadow id pk c) := by
  let s := canonicalShadow id pk c
  have law : s.law id pk := canonical_law id pk c
  change (fun z => (z.1,canonicalShadow id pk z.2)) <$> (physicalRouter id pk x).run s.bytes =ᵈ _
  rw [← router_step id pk x s law,Functor.map_map]
  apply map_fixed
  intro y hy
  simp only [canonical_of_law id pk y.2 (router_preserves id pk x s law y hy),
    Prod.mk.eta]

def roleSign {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) (tag : Label)
    (s : RoleState tail) : ProbComp (Option Bytes × RoleState tail) := do
  let (r,s') ← rolePrivate tag s
  let k := reducedChallenge r.1
  let (full,s'') ← rolePublic id pk (address id pk (challengeKey tag k)) s'
  return (pack (round d k (reducedChallenge full.1)),s'')

theorem rolePublic_view {tail : Nat} (id : String) (pk : PackedPoint) (x : Bytes)
    (s : RoleState tail) :
    (fun z => (z.1,roleView id pk z.2)) <$> rolePublic id pk x s =ᵈ
      (fun z => (z.1,(⟨z.2,nonceView s.privBytes⟩ : MemoSource tail))) <$>
        (liftedRouter id pk x).run (canonicalShadow id pk s.pubBytes) := by
  have law := physical_canonical id pk x s.pubBytes
  simpa only [rolePublic, roleView, Functor.map_map, Function.comp_def] using
    law.map (fun z => (z.1,(⟨z.2,nonceView s.privBytes⟩ : MemoSource tail)))

theorem physical_completed {tail : Nat} (id : String) (pk : PackedPoint) (h : Hash) (c : RawCache tail) :
    (fun z => ((reducedChallenge z.1.1,z.1),canonicalShadow id pk z.2)) <$>
        (physicalRouter id pk (address id pk h)).run c =ᵈ
      completed id pk h (canonicalShadow id pk c) := by
  have a := (physical_canonical id pk (address id pk h) c).map
    (fun z => ((reducedChallenge z.1.1,z.1),z.2))
  simp only [liftedRouter,QueryImpl.mk_apply,StateT.run,routeHashOnly_encode,Functor.map_map] at a
  refine a.trans ?_
  apply map_fixed
  intro z hz
  have k := (completed_preserve id pk h _ (canonical_law id pk c) z hz).2
  simp only [k,Prod.mk.eta]

theorem roleSign_view {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) (tag : Label)
    (s : RoleState tail) :
    (fun z => (z.1,roleView id pk z.2)) <$> roleSign id pk d tag s =ᵈ
      sourceStep id pk d tag (roleView id pk s) := by
  unfold roleSign rolePrivate rolePublic sourceStep
  simp only [map_bind,bind_map_left,map_pure,roleView]
  trans (do
    let z ← ((liftRawImpl tail (fun _ : Label => true)).withCaching tag).run s.privBytes
    let k := reducedChallenge z.1.1
    let v ← completed id pk (challengeKey tag k) (canonicalShadow id pk s.pubBytes)
    pure (pack (round d k v.1.1), (⟨v.2,nonceView z.2⟩ : MemoSource tail)))
  · refine EvalDistEq.bind_right _ ?_
    intro z
    let k := reducedChallenge z.1.1
    have step := physical_completed id pk (challengeKey tag k) s.pubBytes
    simpa only [bind_pure_comp,Functor.map_map,Function.comp_def] using
      step.map (fun v => (pack (round d k v.1.1),(⟨v.2,nonceView z.2⟩ : MemoSource tail)))
  · have hp := rolePrivate_view_nonce tag s.privBytes
    simpa only [bind_map_left,Function.comp_def] using hp.bind_left (fun z => do
      let v ← completed id pk (challengeKey tag z.1) (canonicalShadow id pk s.pubBytes)
      return (pack (round d z.1 v.1.1),(⟨v.2,z.2⟩ : MemoSource tail)))

def roleImpl {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) :
    QueryImpl (Mixed tail) (StateT (RoleState tail) ProbComp) where
  toFun
  | .inl (.inl n) => fun s => (fun c => (c,s)) <$> ($[0..n] : ProbComp (Fin (n+1)))
  | .inl (.inr x) => rolePublic id pk x
  | .inr tag => roleSign id pk d tag

def RoleState.empty (tail : Nat) : RoleState tail := ⟨∅,∅⟩

theorem roleView_empty_law (id : String) (pk : PackedPoint) (tail : Nat) :
    (roleView id pk (RoleState.empty tail)).law id pk := by
  refine ⟨canonical_law _ _ _,?_⟩
  intro tag k impossible
  contradiction

theorem role_run_view {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) {α : Type}
    (p : OracleComp (Mixed tail) α) (s : RoleState tail) :
    (simulateQ (mixedSource id pk d) p).run (roleView id pk s) =ᵈ
      Prod.map _root_.id (roleView id pk) <$> (simulateQ (roleImpl id pk d) p).run s := by
  apply evalDistEq_simulateQ_run_map
  rintro ((n | x) | tag) s
  · simp only [mixedSource, roleImpl, QueryImpl.mk_apply,StateT.run,Functor.map_map]
    exact EvalDistEq.rfl
  · exact (rolePublic_view id pk x s).symm
  · exact (roleSign_view id pk d tag s).symm

theorem role_run_memo {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar) {α : Type}
    (program : OracleComp (Mixed tail) α) :
    (fun p => (p.1,view d (roleView id pk p.2))) <$>
        (simulateQ (roleImpl id pk d) program).run (RoleState.empty tail) =ᵈ
      (simulateQ (mixedTarget id pk d) program).run (view d (roleView id pk (RoleState.empty tail))) := by
  have first := role_run_view id pk d program (RoleState.empty tail)
  have out := first.symm.map (fun p => (p.1,view d p.2))
  simp only [Functor.map_map,Prod.map,id_eq] at out
  exact out.trans (mixed_run_exact id pk d program _ (roleView_empty_law id pk tail))

end
end P521.Spec.SchnorrAdapter
