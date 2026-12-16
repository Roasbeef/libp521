import SchnorrLiftExact
import SchnorrTypedAdapter

/-!
Boundary invariant for the eagerly completed raw cache and its scalar
challenge view. Any first challenge touch performs one scalar draw and
one conditional byte lift; a raw or typed replay keeps both.
-/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrCurve SchnorrRoute Security

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

abbrev HCache := (Hash →ₒ Scalar).QueryCache

local instance shadowScalarSampler : SampleableType Scalar := SampleableType.ofFintype _

structure Shadow (tail : Nat) where
  bytes : RawCache tail
  scalar : HCache

def address (id : String) (pk : PackedPoint) (h : Hash) : Bytes :=
  encodeCell id pk (.inr h)

def Shadow.law {tail : Nat} (id : String) (pk : PackedPoint) (s : Shadow tail) : Prop :=
  ∀ h, s.scalar h = (s.bytes (address id pk h)).map (fun x => reducedChallenge x.1)

def Shadow.empty (tail : Nat) : Shadow tail := ⟨∅,∅⟩

theorem Shadow.empty_law (id : String) (pk : PackedPoint) (tail : Nat) :
    (Shadow.empty tail).law id pk := fun _ => rfl

theorem address_inj (id : String) (pk : PackedPoint) : Function.Injective (address id pk) :=
  fun _ _ h => Sum.inr.inj (encodeCell_inj id pk h)

def liftWithTail (tail : Nat) (c : Scalar) : ProbComp (Raw tail) := do
  let p ← liftChallenge c
  let t ← $ᵗ Fin (256^tail)
  return (p,t)

theorem liftWithTail_support (tail : Nat) (c : Scalar) (y : Raw tail)
    (h : y ∈ support (liftWithTail tail c)) : reducedChallenge y.1 = c := by
  obtain ⟨p,hp,h⟩ := mem_support_bind_peel _ _ h
  obtain ⟨t,_,h⟩ := mem_support_bind_peel _ _ h
  rw [eq_of_mem_support_pure _ h]
  exact liftChallenge_sound c p hp

theorem liftRaw_factored (tail : Nat) :
    liftRaw tail = (($ᵗ Scalar : ProbComp Scalar) >>= liftWithTail tail) := by
  unfold liftRaw uniformLift liftWithTail
  simp only [bind_assoc,bind_pure_comp]

def completed {tail : Nat} (id : String) (pk : PackedPoint) (h : Hash) (s : Shadow tail) :
    ProbComp ((Scalar × Raw tail) × Shadow tail) := do
  let (c,h') ← ((Hash →ₒ Scalar).randomOracle h).run s.scalar
  match s.bytes (address id pk h) with
  | some x => return ((c,x),⟨s.bytes,h'⟩)
  | none => do
    let x ← liftWithTail tail c
    return ((c,x),⟨s.bytes.cacheQuery (address id pk h) x,h'⟩)

def shadowView {tail : Nat} (z : (Scalar × Raw tail) × Shadow tail) :
    Raw tail × RawCache tail := (z.1.2,z.2.bytes)

theorem completed_view {tail : Nat} (id : String) (pk : PackedPoint) (h : Hash) (s : Shadow tail)
    (law : s.law id pk) :
    shadowView <$> completed id pk h s =
      ((liftRawImpl tail (fun _ : Bytes => true)).withCaching (address id pk h)).run s.bytes := by
  have eq := law h
  unfold completed
  rw [randomOracle.run_eq]
  cases ha : s.bytes (address id pk h) with
  | none =>
    have none : s.scalar h = none := eq.trans (by rw [ha]; rfl)
    rw [none, QueryImpl.withCaching_run_none _ ha]
    simp only [map_bind, bind_map_left, Functor.map_map, shadowView, bind_pure_comp,
      liftRawImpl, QueryImpl.mk_apply, ite_true, liftRaw_factored]
  | some x =>
    have hit : s.scalar h = some (reducedChallenge x.1) := eq.trans (by rw [ha]; rfl)
    rw [hit, QueryImpl.withCaching_run_some _ ha]
    simp only [pure_bind,map_pure,shadowView]

theorem completed_preserve {tail : Nat} (id : String) (pk : PackedPoint) (h : Hash) (s : Shadow tail)
    (law : s.law id pk) (z : (Scalar × Raw tail) × Shadow tail)
    (hz : z ∈ support (completed id pk h s)) :
    z.2.law id pk ∧ reducedChallenge z.1.2.1 = z.1.1 := by
  have eq := law h
  unfold completed at hz
  rw [randomOracle.run_eq] at hz
  cases ha : s.bytes (address id pk h) with
  | some x =>
    have hit : s.scalar h = some (reducedChallenge x.1) := eq.trans (by rw [ha]; rfl)
    simp only [hit,ha,pure_bind] at hz
    rw [eq_of_mem_support_pure _ hz]
    exact ⟨law,rfl⟩
  | none =>
    have miss : s.scalar h = none := eq.trans (by rw [ha]; rfl)
    simp only [miss,ha,bind_assoc,pure_bind] at hz
    obtain ⟨c,_,hz⟩ := mem_support_bind_peel _ _ hz
    obtain ⟨x,hx,hz⟩ := mem_support_bind_peel _ _ hz
    rw [eq_of_mem_support_pure _ hz]
    have exactReply := liftWithTail_support tail c x hx
    refine ⟨?_,exactReply⟩
    intro other
    change (s.scalar.cacheQuery h c) other =
      ((s.bytes.cacheQuery (address id pk h) x) (address id pk other)).map _
    by_cases same : other = h
    · subst other
      rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self, Option.map_some, exactReply]
    · rw [QueryCache.cacheQuery_of_ne _ _ same, QueryCache.cacheQuery_of_ne _ _
        (fun collision => same (address_inj id pk collision))]
      exact law other

def routeHashOnly (id : String) (pk : PackedPoint) (x : Bytes) : Option Hash :=
  match route id pk x with
  | some (.inr h) => some h
  | _ => none

theorem routeHashOnly_encode (id : String) (pk : PackedPoint) (h : Hash) :
    routeHashOnly id pk (address id pk h) = some h := by
  simp [routeHashOnly,address,route_encode]

theorem routeHashOnly_sound {id : String} {pk : PackedPoint} {x : Bytes} {h : Hash}
    (eq : routeHashOnly id pk x = some h) : address id pk h = x := by
  unfold routeHashOnly at eq
  split at eq
  · cases eq
    exact route_sound (by assumption)
  · contradiction

def liftedRouter {tail : Nat} (id : String) (pk : PackedPoint) :
    QueryImpl (Bytes →ₒ Raw tail) (StateT (Shadow tail) ProbComp) :=
  ⟨fun x s => match routeHashOnly id pk x with
    | none => (fun z => (z.1,⟨z.2,s.scalar⟩)) <$> ((Bytes →ₒ Raw tail).randomOracle x).run s.bytes
    | some h => (fun z => (z.1.2,z.2)) <$> completed id pk h s⟩

def physicalRouter {tail : Nat} (id : String) (pk : PackedPoint) :
    QueryImpl (Bytes →ₒ Raw tail) (StateT (RawCache tail) ProbComp) :=
  (liftRawImpl tail fun x => (routeHashOnly id pk x).isSome).withCaching

private theorem physicalRouter_on {tail : Nat} (id : String) (pk : PackedPoint)
    (x : Bytes) (s : RawCache tail) (c : Bool)
    (eq : (routeHashOnly id pk x).isSome = c) :
    ((physicalRouter id pk x).run s : ProbComp (Raw tail × RawCache tail)) =
      ((liftRawImpl tail (fun _ : Bytes => c)).withCaching x).run s := by
  unfold physicalRouter
  cases h : s x with
  | none =>
    rw [QueryImpl.withCaching_run_none _ h,QueryImpl.withCaching_run_none _ h]
    simp only [liftRawImpl,QueryImpl.mk_apply,eq]
  | some y =>
    rw [QueryImpl.withCaching_run_some _ h,QueryImpl.withCaching_run_some _ h]

private theorem physicalRouter_off {tail : Nat} (x : Bytes) (s : RawCache tail) :
    ((liftRawImpl tail (fun _ : Bytes => false)).withCaching x).run s =
      ((Bytes →ₒ Raw tail).randomOracle x).run s := by
  cases h : s x with
  | none =>
    rw [QueryImpl.withCaching_run_none _ h,randomOracle.run_eq,h]
    simp only [liftRawImpl,QueryImpl.mk_apply,Bool.false_eq_true,ite_false,bind_pure_comp]
  | some y =>
    rw [QueryImpl.withCaching_run_some _ h,randomOracle.run_eq,h]

theorem router_step {tail : Nat} (id : String) (pk : PackedPoint) (x : Bytes) (s : Shadow tail)
    (law : s.law id pk) :
    (fun z => (z.1,z.2.bytes)) <$> (liftedRouter id pk x).run s =
      (physicalRouter id pk x).run s.bytes := by
  cases hr : routeHashOnly id pk x with
  | some h =>
    rw [physicalRouter_on id pk x s.bytes true (by simp [hr])]
    have he := routeHashOnly_sound hr
    rw [← he]
    simp only [liftedRouter,QueryImpl.mk_apply,StateT.run,routeHashOnly_encode,Functor.map_map]
    exact completed_view id pk h s law
  | none =>
    rw [physicalRouter_on id pk x s.bytes false (by simp [hr]),physicalRouter_off]
    simp only [liftedRouter,QueryImpl.mk_apply,StateT.run,hr,Functor.map_map,Prod.mk.eta,id_map']

theorem router_preserves {tail : Nat} (id : String) (pk : PackedPoint) :
    QueryImpl.PreservesInv (liftedRouter (tail := tail) id pk) (Shadow.law id pk) := by
  intro x s law z hz
  cases hr : routeHashOnly id pk x with
  | some h =>
    simp only [liftedRouter,QueryImpl.mk_apply,StateT.run,hr] at hz
    obtain ⟨w,hw,rfl⟩ := mem_support_map_peel _ _ hz
    exact (completed_preserve id pk h s law w hw).1
  | none =>
    simp only [liftedRouter,QueryImpl.mk_apply,StateT.run,hr] at hz
    obtain ⟨⟨y,c⟩,hy,rfl⟩ := mem_support_map_peel _ _ hz
    intro h
    have away : address id pk h ≠ x := by
      intro eq
      rw [← eq, routeHashOnly_encode] at hr
      contradiction
    change (y,c) ∈ support (((Bytes →ₒ Raw tail).randomOracle x).run s.bytes) at hy
    change s.scalar h = (c (address id pk h)).map (fun x => reducedChallenge x.1)
    rw [randomOracle.run_eq] at hy
    cases hx : s.bytes x with
    | some r =>
      simp only [hx] at hy
      have hc := congrArg Prod.snd (eq_of_mem_support_pure _ hy)
      dsimp only at hc
      rw [hc]
      exact law h
    | none =>
      simp only [hx] at hy
      obtain ⟨u,_,hy⟩ := mem_support_bind_peel _ _ hy
      have hc := congrArg Prod.snd (eq_of_mem_support_pure _ hy)
      dsimp only at hc
      rw [hc,QueryCache.cacheQuery_of_ne _ _ away]
      exact law h

theorem router_run {tail : Nat} (id : String) (pk : PackedPoint) {α : Type}
    (program : OracleComp (Bytes →ₒ Raw tail) α) (s : Shadow tail)
    (law : s.law id pk) :
    (fun z => (z.1,z.2.bytes)) <$> (simulateQ (liftedRouter id pk) program).run s =ᵈ
      (simulateQ (physicalRouter id pk) program).run s.bytes := by
  have steps : QueryImpl.IntertwinesOn (Shadow.law id pk) (fun s => pure s.bytes)
      (liftedRouter (tail := tail) id pk) (physicalRouter id pk) := by
    apply QueryImpl.IntertwinesOn.of_evalDistEq
    intro input before law
    simp only [pure_bind,map_pure,bind_pure_comp]
    rw [router_step id pk input before law]
  let : MeasurableSpace (α × RawCache tail) := ⊤
  apply EvalDistEq.of_evalDist_eq
  simpa only [pure_bind,map_pure,bind_pure_comp,Function.comp_def,Prod.mk.eta,id_map',bind_pure] using
    steps.evalDist_simulateQ_run (router_preserves id pk) program s law (fun a c => pure (a,c))
/-- The signer asks for the scalar first, then the eager adapter asks
for that same byte completion before releasing the signature. The
second scalar lookup is a cache hit, not an independent challenge. -/
def eagerLookup {tail : Nat} (id : String) (pk : PackedPoint) (h : Hash) (s : Shadow tail) :
    ProbComp ((Scalar × Raw tail) × Shadow tail) := do
  let (c,h') ← ((Hash →ₒ Scalar).randomOracle h).run s.scalar
  let (x,s') ← (liftedRouter id pk (address id pk h)).run ⟨s.bytes,h'⟩
  return ((c,x),s')

private theorem completed_hit {tail : Nat} (id : String) (pk : PackedPoint) (h : Hash)
    (s : Shadow tail) (c : Scalar) (hit : s.scalar h = some c) :
    completed id pk h s =
      match s.bytes (address id pk h) with
      | some x => pure ((c,x),s)
      | none => (fun x => ((c,x),⟨s.bytes.cacheQuery (address id pk h) x,s.scalar⟩)) <$>
          liftWithTail tail c := by
  unfold completed
  rw [randomOracle.run_eq,hit,pure_bind]
  cases s.bytes (address id pk h) <;> simp [bind_pure_comp]

theorem eagerLookup_eq {tail : Nat} (id : String) (pk : PackedPoint) (h : Hash) (s : Shadow tail) :
    eagerLookup id pk h s = completed id pk h s := by
  unfold eagerLookup
  trans (do
    let (c,h') ← ((Hash →ₒ Scalar).randomOracle h).run s.scalar
    match s.bytes (address id pk h) with
    | some x => pure ((c,x),⟨s.bytes,h'⟩)
    | none => (fun x => ((c,x),⟨s.bytes.cacheQuery (address id pk h) x,h'⟩)) <$> liftWithTail tail c)
  · rw [randomOracle.run_eq]
    cases h0 : s.scalar h with
    | some c =>
      simp only [pure_bind,liftedRouter,StateT.run,QueryImpl.mk_apply,routeHashOnly_encode]
      rw [completed_hit _ _ _ _ c h0]
      cases s.bytes (address id pk h) <;> simp [bind_pure_comp,Functor.map_map]
    | none =>
      simp only [bind_assoc,pure_bind,liftedRouter,StateT.run,QueryImpl.mk_apply,routeHashOnly_encode]
      apply bind_congr
      intro c
      rw [completed_hit _ _ _ _ c (QueryCache.cacheQuery_self _ _ _)]
      cases s.bytes (address id pk h) <;> simp [bind_pure_comp,Functor.map_map]
  · unfold completed
    apply bind_congr
    rintro ⟨c,h'⟩
    cases s.bytes (address id pk h) <;> simp [bind_pure_comp]


end
end P521.Spec.SchnorrAdapter
