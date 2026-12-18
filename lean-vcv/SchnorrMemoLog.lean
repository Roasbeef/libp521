import SchnorrMemoEager

/-! The typed signer logs only cache misses. The wire adapter records every
signing request, so freshness against its list implies CMA freshness. -/
namespace P521.Spec.SchnorrAdapter
open SchnorrCurve.Short256

open OracleComp OracleSpec SchnorrCurve SchnorrRoute Security

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

local instance : SampleableType Scalar := SampleableType.ofFintype _

abbrev Ambient := unifSpec + HashOracle
abbrev SignLog := QueryLog (Bytes →ₒ TypedSig)

def logged (d : Scalar) {α : Type} (p : OracleComp TypedWorld α) :
    OracleComp Ambient (α × SignLog) :=
  P521Signature.runWithSigningOracle (d • generator)
    d p

theorem logged_bind (d : Scalar) {α β : Type} (p : OracleComp TypedWorld α)
    (k : α → OracleComp TypedWorld β) :
    logged d (p >>= k) = (do
      let (a,l) ← logged d p
      let (b,r) ← logged d (k a)
      return (b,l ++ r)) := by
  simp only [logged,SignatureAlg.runWithSigningOracle_def,simulateQ_bind,
    WriterT.run_bind',bind_pure_comp]
  rfl

theorem logged_pure (d : Scalar) {α : Type} (x : α) :
    logged d (pure x) = pure (x,[]) := by
  simp [logged,SignatureAlg.runWithSigningOracle_def]

theorem logged_left (d : Scalar) (q : Ambient.Domain) :
    logged d (liftM (TypedWorld.query (.inl q))) =
      (fun a => (a,[])) <$> (liftM (Ambient.query q) : OracleComp Ambient _) := by
  simp [logged,SignatureAlg.runWithSigningOracle_def,QueryImpl.passthrough_add]

theorem logged_sign (d : Scalar) (m : Bytes) :
    logged d (typedSign m) = (fun r => (r,[⟨m,r⟩])) <$> signCore d m := by
  simp only [logged,SignatureAlg.runWithSigningOracle_def,typedSign,HasQuery.query,
    simulateQ_spec_query,QueryImpl.passthrough_add,QueryImpl.add_apply_inr,
    SignatureAlg.signingOracle,QueryImpl.run_withLogging_apply,
    fs_sign_core,bind_pure_comp]

theorem logged_erase (d : Scalar) {α : Type} (p : OracleComp TypedWorld α)
    (h : FullHash) :
    (fun z => (z.1.1,z.2)) <$> (simulateQ HashOracle.romImpl (logged d p)).run h =
      (simulateQ (eagerOracle d) p).run h := by
  induction p using OracleComp.inductionOn generalizing h with
  | pure a => simp [logged_pure]
  | query_bind q k ih =>
    have step : (fun z => (z.1.1,z.2)) <$>
        (simulateQ HashOracle.romImpl (logged d (liftM (TypedWorld.query q)))).run h =
        (eagerOracle d q).run h := by
      cases q with
      | inl q =>
        simp only [logged_left,simulateQ_map,StateT.run_map,simulateQ_spec_query,eagerOracle,
          QueryImpl.add_apply_inl,Functor.map_map,Prod.mk.eta,id_map']
      | inr m =>
        change (fun z => (z.1.1,z.2)) <$> (simulateQ HashOracle.romImpl (logged d (typedSign m))).run h = _
        simp only [logged_sign,simulateQ_map,StateT.run_map,eagerOracle,QueryImpl.add_apply_inr,
          Functor.map_map,Prod.mk.eta,id_map']
    simp only [logged_bind,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,simulateQ_pure,
      StateT.run_pure,map_bind,map_pure]
    rw [← step,bind_map_left]
    apply bind_congr
    intro z
    rw [bind_pure_comp]
    exact ih z.1.1 z.2

theorem memo_logged_run (id : String) (pk : PackedPoint) (d : Scalar) {tail : Nat}
    {α : Type} (p : OracleComp (Wire tail) α) :
    (fun z => observe pk (z.1.1,z.2)) <$>
        (simulateQ HashOracle.romImpl (logged d
          ((simulateQ (eagerImpl id pk tail) p).run (State.empty tail)))).run ∅ =
      (simulateQ (mixedTarget id pk d)
        ((simulateQ (memoFrontend id pk tail) p).run (State.empty tail))).run
          ⟨Shadow.empty tail,∅⟩ := by
  have a := congrArg (fun m => observe pk <$> m)
    (logged_erase d ((simulateQ (eagerImpl id pk tail) p).run (State.empty tail)) ∅)
  rw [Functor.map_map,memo_eager_run id pk d p (State.empty tail) ∅
    (Shadow.empty_law id pk tail)] at a
  exact a

theorem logged_mem_bind (d : Scalar) {α β : Type} {p : OracleComp TypedWorld α}
    {k : α → OracleComp TypedWorld β} {b : β} {l : SignLog}
    (h : (b,l) ∈ support (logged d (p >>= k))) :
    ∃ a u v, (a,u) ∈ support (logged d p) ∧ (b,v) ∈ support (logged d (k a)) ∧ l = u ++ v := by
  rw [logged_bind] at h
  obtain ⟨⟨a,u⟩,ha,h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨⟨b',v⟩,hb,h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_mem_support_pure _ h)
  exact ⟨a,u,v,ha,hb,rfl⟩

theorem logged_coins (d : Scalar) {α : Type} (p : ProbComp α) :
    logged d (liftComp p TypedWorld) =
      (fun x => (x,[])) <$> liftComp p Ambient := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [logged_pure]
  | query_bind q k ih =>
    rw [liftComp_bind,liftComp_query,liftComp_bind,liftComp_query]
    change logged d (liftM (TypedWorld.query (.inl (.inl q))) >>= _) =
      (fun x => (x,[])) <$> (liftM (Ambient.query (.inl q)) >>= _)
    simp only [logged_bind,logged_left,bind_map_left,map_bind,ih,List.nil_append,bind_pure_comp]
    simp only [Functor.map_map]

theorem logged_hash (d : Scalar) (m : Bytes) (r : Option PackedPoint) :
    logged d (typedHash m r) =
      (fun c => (c,[])) <$> (query (spec := Ambient) (.inr (m,r)) : OracleComp Ambient E) :=
  logged_left d (.inr (m,r))

private theorem logged_raw (d : Scalar) (id : String) (pk : PackedPoint) (tail : Nat) (x : Bytes)
    (u : Raw tail) (l : SignLog) (h : (u,l) ∈ support (logged d (rawDraw id pk tail x))) :
    l = [] := by
  unfold rawDraw at h
  obtain ⟨a,r,t,ha,ht,rfl⟩ := logged_mem_bind d h
  have hr : r = [] := by
    unfold drawPrefix at ha
    split at ha
    · obtain ⟨b,m,n,hb,hn,rfl⟩ := logged_mem_bind d ha
      simp only [logged_coins,logged_hash,support_map,Set.mem_image,Prod.mk.injEq] at hb hn
      obtain ⟨_,_,_,rfl⟩ := hb
      obtain ⟨_,_,_,rfl⟩ := hn
      rfl
    · rw [logged_coins] at ha
      obtain ⟨_,_,e⟩ := mem_support_map_peel _ _ ha
      exact (congrArg Prod.snd e)
  rw [map_eq_bind_pure_comp] at ht
  obtain ⟨b,m,n,hb,hn,rfl⟩ := logged_mem_bind d ht
  simp only [Function.comp_apply,logged_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hn
  rw [logged_coins] at hb
  obtain ⟨_,_,e⟩ := mem_support_map_peel _ _ hb
  rw [hr,hn.2,show m = [] from (congrArg Prod.snd e)]
  rfl

private theorem logged_fill (d : Scalar) (id : String) (pk : PackedPoint) {tail : Nat} (x : Bytes)
    (s t : State tail) (u : Raw tail) (l : SignLog)
    (h : ((u,t),l) ∈ support (logged d ((fillRaw id pk tail x).run s))) :
    l = [] ∧ t.seen = s.seen := by
  simp only [fillRaw,StateT.run] at h
  cases hx : s.raw x with
  | some r =>
    simp only [hx,logged_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at h
    exact ⟨h.2,congrArg State.seen h.1.2⟩
  | none =>
    simp only [hx] at h
    obtain ⟨a,r,b,ha,hb,rfl⟩ := logged_mem_bind d h
    simp only [logged_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hb
    rw [logged_raw d id pk tail x _ _ ha,hb.2,hb.1.2]
    exact ⟨rfl,rfl⟩

private theorem logged_aux (d : Scalar) (id : String) (pk : PackedPoint) {tail : Nat} (x : Aux)
    (s t : State tail) (u : Bytes) (l : SignLog)
    (h : ((u,t),l) ∈ support (logged d ((readAux id pk tail x).run s))) :
    l = [] ∧ t.seen = s.seen := by
  rw [readAux,StateT.run_map,map_eq_bind_pure_comp] at h
  obtain ⟨⟨a,s'⟩,r,b,ha,hb,rfl⟩ := logged_mem_bind d h
  obtain ⟨rfl,e⟩ := logged_fill d id pk _ s _ _ _ ha
  simp only [Function.comp_apply,logged_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hb
  rw [hb.2,hb.1.2]
  exact ⟨rfl,e⟩

def Covers {tail : Nat} (s t : State tail) (l : SignLog) : Prop :=
  ∀ m : Bytes, m ∈ s.seen.map Subtype.val ∨ m ∈ l.map Sigma.fst → m ∈ t.seen.map Subtype.val

private theorem logged_step (d : Scalar) (id : String) (pk : PackedPoint) {tail : Nat}
    (q : (Wire tail).Domain) (s t : State tail) (u : (Wire tail).Range q) (l : SignLog)
    (h : ((u,t),l) ∈ support (logged d ((eagerImpl id pk tail q).run s))) :
    Covers s t l := by
  rcases q with ((i | ask) | ask)
  · have coin : (eagerImpl id pk tail (.inl (.inl i))).run s =
        (fun a => (a,s)) <$> (liftM (TypedWorld.query (.inl (.inl i))) : OracleComp TypedWorld _) := by
      simp [eagerImpl,impl]
    rw [coin,map_eq_bind_pure_comp] at h
    obtain ⟨a,r,b,ha,hb,rfl⟩ := logged_mem_bind d h
    rw [logged_left] at ha
    obtain ⟨_,_,e⟩ := mem_support_map_peel _ _ ha
    simp only [Function.comp_apply,logged_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hb
    simp [Covers,hb.1.2,hb.2,show r = [] from congrArg Prod.snd e]
  · change ((u,t),l) ∈ support (logged d ((runRaw id pk tail ask).run s)) at h
    simp only [runRaw,StateT.run] at h
    obtain ⟨⟨a,s'⟩,r,b,ha,hb,rfl⟩ := logged_mem_bind d h
    obtain ⟨rfl,e⟩ := logged_fill d id pk _ s _ _ _ ha
    simp only [logged_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hb
    simp [Covers,hb.1.2,hb.2,e]
  · change ((u,t),l) ∈ support (logged d ((runSignEager id pk tail ask).run s)) at h
    simp only [runSignEager,StateT.run] at h
    obtain ⟨⟨a,s'⟩,r,b,ha,hb,rfl⟩ := logged_mem_bind d h
    obtain ⟨rfl,e⟩ := logged_aux d id pk _ s _ _ _ ha
    split at hb
    · simp only [logged_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hb
      simp [Covers,hb.1.2,hb.2,e,recordSign]
      intro _ bound hmem
      exact Or.inr ⟨bound,hmem⟩
    · obtain ⟨y,f,g,hy,hg,rfl⟩ := logged_mem_bind d hb
      rw [logged_sign] at hy
      obtain ⟨_,_,eq⟩ := mem_support_map_peel _ _ hy
      obtain ⟨⟨v,s''⟩,j,k,hv,hk,rfl⟩ := logged_mem_bind d hg
      obtain ⟨rfl,ee⟩ := logged_fill d id pk _ _ _ _ _ hv
      simp only [logged_pure,support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hk
      rw [hk.1.2,hk.2,Prod.mk.inj eq |>.2]
      simp [Covers,ee,recordSign,e,or_comm]

theorem logged_covers (d : Scalar) (id : String) (pk : PackedPoint) {tail : Nat} {α : Type}
    (p : OracleComp (Wire tail) α) (s t : State tail) (u : α) (l : SignLog)
    (h : ((u,t),l) ∈ support (logged d ((simulateQ (eagerImpl id pk tail) p).run s))) :
    Covers s t l := by
  induction p using OracleComp.inductionOn generalizing s l with
  | pure a =>
    simp only [simulateQ_pure,StateT.run_pure,logged_pure,support_pure,Set.mem_singleton_iff,
      Prod.mk.injEq] at h
    simp [Covers,h.1.2,h.2]
  | query_bind q k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind] at h
    obtain ⟨⟨a,s'⟩,r,b,ha,hb,rfl⟩ := logged_mem_bind d h
    intro m hm
    rw [List.map_append,List.mem_append,← or_assoc] at hm
    exact ih a s' b hb m (hm.imp_left (logged_step d id pk q s s' a r ha m))

end
end P521.Spec.SchnorrAdapter
