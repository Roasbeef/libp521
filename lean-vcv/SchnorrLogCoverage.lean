import SchnorrWireExperiment
import SchnorrDynamicLog

/-! Provenance of the samples and logs in the actual split frontend. -/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrRoute SchnorrCurve Security TwoRoleOracle
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

abbrev StatePair (tail : Nat) := State tail × Tables Bytes (Raw tail)

def InNonceDomain (id : String) (a : Bytes) : Prop :=
  ∃ xs, a = Security.query id 98 "schnorr/nonce" xs

def Covered {tail : Nat} (id : String) (d : Scalar) (s : StatePair tail) : Prop :=
  (s.2.overlap = true ↔ s.2.intersection) ∧
    (∀ a, s.2.priv a ≠ none →
      ∃ (ask : WireSign) (mask : Bytes), mask.size = 66 ∧
        (ask.1,mask) ∈ s.1.auxLog ∧ a = nonceAddr id d ask mask) ∧
    ∀ a, s.2.pub a ≠ none → InNonceDomain id a → a ∈ s.1.rawLog

private theorem addr_domain (id : String) (d : Scalar) (ask : WireSign) (mask : Bytes) :
    InNonceDomain id (nonceAddr id d ask mask) :=
  ⟨(request d ask).fields (maskProfile id mask), rfl⟩

theorem cell_disjoint (id : String) (key : PackedPoint) (c : Cell) :
    ¬ InNonceDomain id (encodeCell id key c) := by
  rintro ⟨ls, h⟩
  rcases c with a | ⟨m,r⟩
  · have neq := (domain_inj (by decide : (text "schnorr/aux").size < 2^64)
      (by decide : (text "schnorr/nonce").size < 2^64)
      (by decide : 66 < 2^64) (by decide : 98 < 2^64) h).1
    contradiction
  · cases r with
    | none =>
      have neq := (domain_inj (by decide : (text "schnorr/ideal-zero").size < 2^64)
        (by decide : (text "schnorr/nonce").size < 2^64)
        (by decide : 98 < 2^64) (by decide : 98 < 2^64) h).1
      contradiction
    | some b =>
      have neq := (domain_inj (by decide : (text "schnorr/challenge").size < 2^64)
        (by decide : (text "schnorr/nonce").size < 2^64)
        (by decide : 98 < 2^64) (by decide : 98 < 2^64) h).1
      contradiction

def compiled {tail : Nat} {α : Type} (id : String) (pk : PackedPoint)
    (p : OracleComp (Frontend tail) α) (c : Tables Bytes (Raw tail)) :
    ProbComp (α × Tables Bytes (Raw tail)) :=
  (simulateQ (rawHandler false) (simulateQ (compilePrefix id pk tail) p)).run c

def trackedImpl (id : String) (pk : PackedPoint) (tail : Nat) (d : Scalar) :
    QueryImpl (Wire tail) (StateT (StatePair tail) ProbComp) where
  toFun q := fun s => do
    let ((ans,st),cells) ← compiled id pk ((handleLogged id tail d pk q).run s.1) s.2
    return (ans,(st,cells))

private theorem recordPub {tail : Nat} {id : String} {d : Scalar}
    (st : State tail) (c : Tables Bytes (Raw tail)) (a : Bytes) (r : Raw tail)
    (h : Covered id d (st,c)) :
    Covered id d ({st with rawLog := a :: st.rawLog}, c.record (false,a) r) := by
  refine ⟨c.record_tracked _ _ h.1, h.2.1, ?_⟩
  intro q hq dom
  by_cases he : q = a
  · simp [he]
  · change c.pub.cacheQuery a r q ≠ none at hq
    rw [QueryCache.cacheQuery_of_ne _ _ he] at hq
    exact .tail _ (h.2.2 q hq dom)

private theorem recordCell {tail : Nat} {id : String} {d : Scalar}
    (st : State tail) (c : Tables Bytes (Raw tail)) (pk : PackedPoint) (k : Cell) (r : Raw tail)
    (h : Covered id d (st,c)) :
    Covered id d (st, c.record (false,encodeCell id pk k) r) := by
  refine ⟨c.record_tracked _ _ h.1, h.2.1, ?_⟩
  intro q hq dom
  have he : q ≠ encodeCell id pk k := fun e => cell_disjoint id pk k (e ▸ dom)
  change c.pub.cacheQuery (encodeCell id pk k) r q ≠ none at hq
  rw [QueryCache.cacheQuery_of_ne _ _ he] at hq
  exact h.2.2 q hq dom

private theorem recordPriv {tail : Nat} {id : String} {d : Scalar}
    (st : State tail) (c : Tables Bytes (Raw tail)) (ask : WireSign) (mask : Bytes)
    (width : mask.size = 66) (r : Raw tail) (h : Covered id d (st,c)) :
    Covered id d (recordSign st ask mask, c.record (true, nonceAddr id d ask mask) r) := by
  refine ⟨c.record_tracked _ _ h.1, ?_, h.2.2⟩
  intro q hq
  by_cases he : q = nonceAddr id d ask mask
  · exact ⟨ask,mask,width,by simp [recordSign],he⟩
  · change c.priv.cacheQuery (nonceAddr id d ask mask) r q ≠ none at hq
    rw [QueryCache.cacheQuery_of_ne _ _ he] at hq
    obtain ⟨a,m,w,mh,addr⟩ := h.2.1 q hq
    exact ⟨a,m,w,by simp [recordSign,mh],addr⟩

private theorem compiled_pure {tail : Nat} {α : Type} (id : String) (pk : PackedPoint)
    (x : α) (c : Tables Bytes (Raw tail)) :
    compiled id pk (pure x : OracleComp (Frontend tail) α) c = pure (x,c) := by
  simp [compiled]

private theorem compiled_bind {tail : Nat} {α β : Type} (id : String) (pk : PackedPoint)
    (x : OracleComp (Frontend tail) α) (f : α → OracleComp (Frontend tail) β)
    (c : Tables Bytes (Raw tail)) :
    compiled id pk (x >>= f) c =
      (compiled id pk x c >>= fun z => compiled id pk (f z.1) z.2) := by
  simp [compiled, StateT.run_bind]

private def rawStep {tail : Nat} (a : Bool × Bytes) (c : Tables Bytes (Raw tail)) :=
  ((handler false) a).run c

private theorem rawStep_record {tail : Nat} (a : Bool × Bytes) (c : Tables Bytes (Raw tail))
    (z : Raw tail × Tables Bytes (Raw tail)) (h : z ∈ support (rawStep a c)) :
    z.2 = c.record a z.1 := by
  rw [rawStep, handler_run, mem_support_bind_iff] at h
  obtain ⟨⟨r,_⟩,_,hz⟩ := h
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst z
  rfl

private theorem compiled_private {tail : Nat} (id : String) (pk : PackedPoint)
    (a : Bytes) (c : Tables Bytes (Raw tail)) :
    compiled id pk (askPrivate (tail := tail) a) c = rawStep (true,a) c := by
  simp [compiled, askPrivate, compilePrefix, rawHandler, rawStep]

private theorem compiled_public {tail : Nat} (id : String) (pk : PackedPoint)
    (a : Bytes) (c : Tables Bytes (Raw tail)) :
    compiled id pk (HasQuery.query (spec := Frontend tail) (.inl (.inr (.inr a)))) c =
      rawStep (false,a) c := by
  simp [compiled, compilePrefix, rawHandler, rawStep]

private theorem compiled_cell {tail : Nat} (id : String) (pk : PackedPoint)
    (k : Cell) (c : Tables Bytes (Raw tail)) :
    compiled id pk (askCell (tail := tail) k) c =
      (fun z => (z.1.1,z.2)) <$> rawStep (false,encodeCell id pk k) c := by
  simp [compiled, askCell, compilePrefix, rawHandler, rawStep, StateT.run_map]

private theorem compiled_coin {tail : Nat} (id : String) (pk : PackedPoint)
    (i : Nat) (c : Tables Bytes (Raw tail)) :
    compiled id pk (HasQuery.query (spec := Frontend tail) (.inl (.inl i))) c =
      (fun z => (z,c)) <$> HasQuery.query (spec := unifSpec) i := by
  simp [compiled, compilePrefix, rawHandler, coins, bind_pure_comp]

theorem tracked_preserves {tail : Nat} (id : String) (d : Scalar) (pk : PackedPoint) :
    QueryImpl.PreservesInv (trackedImpl id pk tail d) (Covered id d) := by
  rintro ((i | ⟨raw,w⟩) | ask) ⟨s,c⟩ h z hz
  · have step :
        ((handleLogged id tail d pk (.inl (.inl i))).run s) = (do
          let x ← HasQuery.query (spec := Frontend tail) (.inl (.inl i))
          pure (x,s)) := rfl
    change z ∈ support (compiled id pk
      ((handleLogged id tail d pk (.inl (.inl i))).run s) c >>= _) at hz
    simp only [step, compiled_bind, compiled_pure, compiled_coin, bind_assoc, pure_bind, bind_map_left,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨a,_,rfl⟩ := hz
    exact h
  · have step :
        ((handleLogged id tail d pk (.inl (.inr (raw,w)))).run s) = (do
          let x ← HasQuery.query (spec := Frontend tail) (.inl (.inr (.inr raw)))
          pure (rawPrefix x w.val,{s with rawLog := raw :: s.rawLog})) := rfl
    change z ∈ support (compiled id pk
      ((handleLogged id tail d pk (.inl (.inr (raw,w)))).run s) c >>= _) at hz
    simp only [step, compiled_bind, compiled_pure, compiled_public, bind_assoc, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨⟨r,c'⟩,hr,rfl⟩ := hz
    have eq := rawStep_record _ _ _ hr
    change c' = c.record (false,raw) r at eq
    subst c'
    exact recordPub s c raw r h
  · have step : ((handleLogged id tail d pk (.inr ask)).run s) = (do
          let z ← signLogged id tail d ask
          pure (z.answer,recordSign s ask z.mask)) := rfl
    change z ∈ support (compiled id pk
      ((handleLogged id tail d pk (.inr ask)).run s) c >>= _) at hz
    simp only [step, signLogged, compiled_bind, compiled_pure,
      compiled_cell, compiled_private, bind_assoc, pure_bind, bind_map_left,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨⟨ax,ca⟩,ha,⟨nx,cn⟩,hn,⟨cx,cc⟩,hc,rfl⟩ := hz
    have ea := rawStep_record _ _ _ ha
    have en := rawStep_record _ _ _ hn
    have ec := rawStep_record _ _ _ hc
    dsimp only at ea en ec
    subst ca
    subst cn
    subst cc
    exact recordCell _ _ _ _ _ (recordPriv _ _ _ _ (by simp [maskDraw,be]) _
      (recordCell _ _ _ _ _ h))

theorem tracked_run {tail : Nat} {α : Type} (id : String) (d : Scalar) (pk : PackedPoint)
    (p : OracleComp (Wire tail) α) (s : StatePair tail) :
    compiled id pk ((simulateQ (handleLogged id tail d pk) p).run s.1) s.2 =
      (fun z : α × StatePair tail => ((z.1,z.2.1),z.2.2)) <$>
        (simulateQ (trackedImpl id pk tail d) p).run s := by
  have he : trackedImpl id pk tail d =
      ((QueryImpl.compose (rawHandler false) (compilePrefix id pk tail)).mapStateTBase
        (handleLogged id tail d pk)).flattenStateT := by
    ext t : 1
    funext x
    rcases x with ⟨st,c⟩
    change ((trackedImpl id pk tail d) t).run (st,c) =
      ((((QueryImpl.compose (rawHandler false) (compilePrefix id pk tail)).mapStateTBase
        (handleLogged id tail d pk)).flattenStateT) t).run (st,c)
    rw [QueryImpl.flattenStateT_mapStateTBase_apply_run]
    change (compiled id pk ((handleLogged id tail d pk t).run st) c >>= fun y =>
        pure (y.1.1,(y.1.2,y.2))) = _
    simp only [compiled, QueryImpl.simulateQ_compose, map_eq_bind_pure_comp,
      Function.comp_def]
  rw [he]
  unfold compiled
  rw [← QueryImpl.simulateQ_compose,
    simulateQ_mapStateTBase_run_eq_map_flattenStateT]

theorem covered_empty {tail : Nat} (id : String) (d : Scalar) :
    Covered id d (State.empty tail,Tables.empty) := by
  simp [Covered,Tables.empty,Tables.intersection]

theorem covered_witness {tail : Nat} (id : String) (d : Scalar) (hd : d ≠ 0)
    (s : StatePair tail) (h : Covered id d s) (bad : Overlap s.2) :
    (maskWitness id (d • generator) s.1.auxLog s.1.rawLog).isSome = true := by
  obtain ⟨a,hp,hq⟩ := h.1.mp bad
  obtain ⟨ask,mask,width,logged,rfl⟩ := h.2.1 a hp
  exact maskWitness_complete id d hd _ _ ask.1 mask ask.2.val width logged
    (h.2.2 _ hq (addr_domain id d ask mask))

theorem compiled_overlap_witness {tail : Nat} {α : Type}
    (id : String) (d : Scalar) (hd : d ≠ 0) (pk : PackedPoint)
    (p : OracleComp (Wire tail) α) (z : (α × State tail) × Tables Bytes (Raw tail))
    (hz : z ∈ support (compiled id pk
      ((simulateQ (handleLogged id tail d pk) p).run (State.empty tail)) Tables.empty))
    (hit : Overlap z.2) :
    (maskWitness id (d • generator) z.1.2.auxLog z.1.2.rawLog).isSome = true := by
  rw [tracked_run id d pk p (State.empty tail, Tables.empty), support_map] at hz
  obtain ⟨r,hr,rfl⟩ := hz
  have inv := OracleComp.simulateQ_run_preservesInv
    (trackedImpl id pk tail d) (Covered id d) (tracked_preserves id d pk)
    p _ (covered_empty id d) _ hr
  exact covered_witness id d hd _ inv hit

-- The verifier either rejects without reading the oracle or queries
-- one public challenge cell. Neither case adds a nonce-domain probe.
private theorem verify_covered {tail : Nat} (id : String) (d : Scalar) (pk : PackedPoint)
    (m : Msg) (sig : Bytes) (s : State tail) (c : Tables Bytes (Raw tail))
    (inv : Covered id d (s,c)) (z : Bool × Tables Bytes (Raw tail))
    (hz : z ∈ support (compiled id pk (verifyBody pk m sig) c)) :
    Covered id d (s,z.2) := by
  unfold verifyBody at hz
  split at hz
  · simp only [compiled_bind, compiled_pure, compiled_cell, bind_map_left,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨⟨r,c'⟩,hr,rfl⟩ := hz
    have eq := rawStep_record _ _ _ hr
    dsimp only at eq
    subst c'
    exact recordCell _ _ _ _ _ inv
  · simp only [compiled_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact inv

theorem byte_overlap_witness (id : String) (d : Scalar) (hd : d ≠ 0) (pk : PackedPoint)
    (tail : Nat) (a : WireAdversary tail)
    (z : (Bool × DynamicLog) × Tables Bytes (Raw tail))
    (hz : z ∈ support ((simulateQ (rawHandler false) (byteGame id pk tail d a)).run Tables.empty))
    (hit : Overlap z.2) :
    (maskWitness id (d • generator) z.1.2.masks z.1.2.probes).isSome = true := by
  change z ∈ support (compiled id pk (frontendGame id pk tail d a) Tables.empty) at hz
  simp only [frontendGame, compiled_bind, compiled_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨⟨⟨m,sig⟩,s⟩,c⟩,hr,⟨ok,t⟩,hv,rfl⟩ := hz
  rw [tracked_run id d pk (a pk) (State.empty tail, Tables.empty), support_map] at hr
  obtain ⟨⟨ans,st,cache⟩,hp,eq⟩ := hr
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  have inv := OracleComp.simulateQ_run_preservesInv
    (trackedImpl id pk tail d) (Covered id d) (tracked_preserves id d pk)
    (a pk) _ (covered_empty id d) _ hp
  exact covered_witness id d hd _ (verify_covered id d pk m sig _ _ inv (ok,t) hv) hit

-- Charge the union as a single event, even when the forged signature
-- verifies and the adversary also queried a private nonce address.
theorem byte_forgery_or_witness (id : String) (d : Scalar) (hd : d ≠ 0) (pk : PackedPoint)
    (tail : Nat) (a : WireAdversary tail) :
    Pr{let z ← (simulateQ rawBare (byteGame id pk tail d a)).run ∅}[z.1.1 = true] ≤
      Pr{let z ← (simulateQ (rawHandler false) (byteGame id pk tail d a)).run Tables.empty}[
        z.1.1 = true ∨
        (maskWitness id (d • generator) z.1.2.masks z.1.2.probes).isSome = true] := by
  let program := byteGame id pk tail d a
  have h := (raw_shared_run program Tables.empty).prEvent_eq (fun z => z.1.1 = true)
  simp only [Tables.empty, Tables.shared, QueryCache.empty_apply, Option.or_none, prEvent_norm,
    Prod.map, id_eq] at h
  change Pr{let z ← (simulateQ rawBare program).run ∅}[z.1.1 = true] =
    Pr{let z ← (simulateQ (rawHandler true) program).run Tables.empty}[z.1.1 = true] at h
  rw [h]
  refine (raw_agree.symm.dominatedUntilBad.prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (raw_preserves_overlap false) program Tables.empty trivial
    (fun z => z.1.1 = true)).trans ?_
  apply prEvent_mono_of_support
  intro z hz win
  exact win.imp_right (byte_overlap_witness id d hd pk tail a z hz)

end
end P521.Spec.SchnorrAdapter
