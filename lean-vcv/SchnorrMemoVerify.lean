import SchnorrTrial
import SchnorrMemoLog

/-! Verify a parsed wire forgery against the same challenge, or use the
logged mask witness to sign a fresh message in the typed game. -/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrCurve SchnorrRoute Security
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

local instance : SampleableType Scalar := SampleableType.ofFintype _

private theorem completed_scalar (id : String) (pk : XOnly) {tail : Nat}
    (t : Hash) (s : Shadow tail) (law : s.law id pk) :
    (fun z => reducedChallenge z.1.2.1) <$> completed id pk t s =ᵈ
      Prod.fst <$> ((Hash →ₒ Scalar).randomOracle t).run s.scalar := by
  have same : (fun z => reducedChallenge z.1.2.1) <$> completed id pk t s =
      (fun z => z.1.1) <$> completed id pk t s := by
    simp only [map_eq_bind_pure_comp]
    apply bind_congr_of_forall_mem_support
    intro z hz
    exact congrArg pure (completed_preserve id pk t s law z hz).2
  rw [same,completed,map_bind,map_eq_bind_pure_comp]
  apply EvalDistEq.bind_right
  rintro ⟨c,h⟩
  cases s.bytes (address id pk t) with
  | some r => simp
  | none =>
    simp only [map_bind,map_pure,Function.comp_apply]
    exact OracleComp.EvalDistEq.bind_const _ _

private theorem typed_verify (p : Point) (m : Bytes) (sig : TypedSig) (h : FullHash) :
    (simulateQ HashOracle.romImpl (P521Signature.verify p m sig)).run' h =
      (fun z => rSigma.verify p sig.1 z.1 sig.2) <$>
        (HashOracle.randomOracle (m,sig.1)).run h := by
  have check : P521Signature.verify p m sig = (do
      let c ← query (spec := Ambient) (.inr (m,sig.1))
      return rSigma.verify p sig.1 c sig.2) := rfl
  rw [check,StateT.run'_eq]
  simp only [simulateQ_bind,simulateQ_pure,HasQuery.query,simulateQ_spec_query,OracleSpec.romImpl,
    QueryImpl.add_apply_inr,StateT.run_bind,StateT.run_pure,map_bind,map_pure]
  rw [bind_pure_comp]
  rfl

private theorem verify_same (id : String) (pk : XOnly) (d : Scalar) {tail : Nat}
    (key : SchnorrCurve.encode (d • generator) = some pk) (m : Msg) (sig : Bytes)
    (s : State tail) (h : FullHash) (law : (adapterView pk s h).pubState.law id pk)
    (r : XOnly) (z : Scalar) (parse : unpack sig = some (some r,z)) :
    (simulateQ (mixedTarget id pk d) (memoVerify id pk m sig)).run' (adapterView pk s h) =ᵈ
      (simulateQ HashOracle.romImpl (P521Signature.verify (normal (d • generator))
        m.val (some r,z))).run' h := by
  have norm : normal (d • generator) = point pk := by rw [← lift_encode,key]; rfl
  rw [typed_verify,norm]
  have step := (completed_scalar id pk (m,some r) _ law).map
    (fun c => rSigma.verify (point pk) (some r) c z)
  change _ =ᵈ _ <$> (HashOracle.randomOracle (m.val,some r)).run h
  have e : (adapterView pk s h).pubState.scalar = restrictHash h := rfl
  rw [e,← restrictHash_run] at step
  simp only [Functor.map_map] at step
  simp only [memoVerify,parse,StateT.run'_eq,askFull,HasQuery.query,simulateQ_bind,simulateQ_pure,
    simulateQ_spec_query,StateT.run_bind,StateT.run_pure,map_bind,map_pure]
  simp only [mixedTarget,liftedRouter,QueryImpl.mk_apply,StateT.run,routeHashOnly_encode,
    bind_pure_comp,Functor.map_map]
  exact step

private def finish (id : String) (p : Point) {tail : Nat} (m : Msg) (sig : Bytes)
    (s : State tail) : OracleComp TypedWorld (Bytes × TypedSig) :=
  match maskWitness id p s.auxLog s.rawLog with
  | some witness => witnessForge witness (s.seen.map Subtype.val)
  | none => pure (m.val,(unpack sig).getD (none,0))

private def typedEnd (id : String) (d : Scalar) {tail : Nat} (m : Msg) (sig : Bytes)
    (s : State tail) (l : SignLog) : OracleComp Ambient Bool := do
  let p := normal (d • generator)
  let ((msg,result),extra) ← logged d (finish id p m sig s)
  let ok ← P521Signature.verify p msg result
  return !(l ++ extra).wasQueried msg && ok

private theorem trial_eq (id : String) (pk : XOnly) (d : Scalar) {tail : Nat}
    (key : SchnorrCurve.encode (d • generator) = some pk) (a : WireAdversary tail) :
    typedTrial id d tail a = (do
      let (((m,sig),s),l) ← logged d ((simulateQ (eagerImpl id pk tail) (a pk)).run (State.empty tail))
      typedEnd id d m sig s l) := by
  have eq : (augmentedAdversary id tail a).main (normal (d • generator)) = (do
      let z ← (simulateQ (eagerImpl id pk tail) (a pk)).run (State.empty tail)
      finish id (normal (d • generator)) z.1.1 z.1.2 z.2) := by
    simp [augmentedAdversary,encode_normal,key,finish]
    apply bind_congr
    intro z
    cases maskWitness id (normal (d • generator)) z.2.auxLog z.2.rawLog <;> rfl
  dsimp only [typedTrial]
  rw [eq]
  rw [← show ∀ p : OracleComp TypedWorld (Bytes × TypedSig), logged d p =
      P521Signature.runWithSigningOracle (normal (d • generator))
        (orient (flip (d • generator)) d) p from fun _ => rfl]
  simp only [logged_bind,typedEnd,bind_assoc,pure_bind]

private theorem covered_fresh {tail : Nat} {s : State tail} {l : SignLog} (m : Bytes)
    (cover : Covers (State.empty tail) s l) (fresh : m ∉ s.seen.map Subtype.val) :
    l.wasQueried m = false := by
  rw [QueryLog.wasQueried_eq_decide_mem_map_fst]
  rw [decide_eq_false_iff_not]
  exact fun hm => fresh (cover _ (.inr hm))

private theorem witness_end (id : String) (d : Scalar) {tail : Nat}
    (m : Msg) (sig : Bytes) (s : State tail) (l : SignLog) (h : FullHash)
    (cover : Covers (State.empty tail) s l)
    (a : Scalar) (hit : maskWitness id (normal (d • generator)) s.auxLog s.rawLog = some a) :
    Pr{let b ← (simulateQ HashOracle.romImpl (typedEnd id d m sig s l)).run' h}[b = true] = 1 := by
  let fresh := freshMessage (s.seen.map Subtype.val)
  let t := (fresh,SchnorrCurve.encode generator)
  have free := covered_fresh fresh cover (freshMessage_not_mem _)
  dsimp only [fresh] at free
  have valid : ∀ c : Scalar, rSigma.verify (normal (d • generator))
      (SchnorrCurve.encode generator) c (witnessResponse a c).2 = true :=
    fun c => witnessResponse_valid _ a c (maskWitness_sound id hit)
  have eq : typedEnd id d m sig s l = (do
      let c ← query (spec := Ambient) (.inr t)
      let c' ← query (spec := Ambient) (.inr t)
      return rSigma.verify (normal (d • generator)) (SchnorrCurve.encode generator)
        c' (witnessResponse a c).2) := by
    simp only [typedEnd,finish,hit,witnessForge,logged_bind,logged_hash,logged_pure,
      bind_map_left,bind_assoc,pure_bind,List.append_nil,free,Bool.not_false,Bool.true_and,bind_pure]
    rfl
  rw [eq,StateT.run'_eq]
  simp only [simulateQ_bind,HasQuery.query,simulateQ_spec_query,OracleSpec.romImpl,
    QueryImpl.add_apply_inr,simulateQ_pure,StateT.run_bind,StateT.run_pure]
  rw [randomOracle.run_eq]
  cases e : h t <;> simp [e,valid,prEvent_true_eq_one]

private theorem end_bound (id : String) (pk : XOnly) (d : Scalar) {tail : Nat}
    (key : SchnorrCurve.encode (d • generator) = some pk)
    (m : Msg) (sig : Bytes) (s : State tail) (l : SignLog) (h : FullHash)
    (cover : Covers (State.empty tail) s l)
    (law : (adapterView pk s h).pubState.law id pk) :
    Pr{let b ← (simulateQ (mixedTarget id pk d) (memoVerify id pk m sig)).run' (adapterView pk s h)}[
      (decide (m ∉ s.seen) && b) = true ∨
        (maskWitness id (normal (d • generator)) s.auxLog s.rawLog).isSome = true] ≤
      Pr{let b ← (simulateQ HashOracle.romImpl (typedEnd id d m sig s l)).run' h}[b = true] := by
  cases hit : maskWitness id (normal (d • generator)) s.auxLog s.rawLog with
  | some a =>
    rw [witness_end id d m sig s l h cover a hit]
    simp
  | none =>
    by_cases fresh : m ∉ s.seen
    · have free := covered_fresh m.val cover (fun hm => by
        obtain ⟨m',hm',eq⟩ := List.mem_map.mp hm
        exact fresh (Subtype.ext eq ▸ hm'))
      cases parse : unpack sig with
      | none => simp [memoVerify,parse]
      | some t =>
        rcases t with ⟨_ | r,z⟩
        · simp [memoVerify,parse]
        · have finish_eq : typedEnd id d m sig s l =
              P521Signature.verify (normal (d • generator)) m.val (some r,z) := by
            simp only [typedEnd,finish,hit,parse,Option.getD_some,logged_pure,pure_bind,
              List.append_nil,free,Bool.not_false,Bool.true_and,bind_pure]
          rw [finish_eq]
          simpa [fresh] using ((verify_same id pk d key m sig s h law r z parse).prEvent_eq
            (fun b => b = true)).le
    · simp [fresh]

theorem memo_le_typed (id : String) (pk : XOnly) (tail : Nat) (d : Scalar)
    (key : SchnorrCurve.encode (d • generator) = some pk) (a : WireAdversary tail) :
    Pr{let z ← (simulateQ (mixedTarget id pk d) (memoGame id pk tail a)).run' ⟨Shadow.empty tail,∅⟩}[
      z.1 = true ∨ (maskWitness id (normal (d • generator)) z.2.masks z.2.probes).isSome = true] ≤
    Pr{let x ← (simulateQ HashOracle.romImpl (typedTrial id d tail a)).run' ∅}[x = true] := by
  rw [trial_eq id pk d key a]
  simp only [memoGame,StateT.run'_eq,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,
    ← memo_logged_run id pk d (a pk),bind_map_left,map_bind,map_pure]
  apply prEvent_bind_mono_of_support
  rintro ⟨⟨⟨⟨m,sig⟩,s⟩,l⟩,h⟩ hz
  have cover := logged_covers d id pk (a pk) (State.empty tail) s (m,sig) l
    (mem_support_of_mem_support_simulateQ_run _ _ _ hz)
  have seen : (((m,sig),logsOnly s),adapterView pk s h) ∈ support
      ((simulateQ (mixedTarget id pk d)
        ((simulateQ (memoFrontend id pk tail) (a pk)).run (State.empty tail))).run
          ⟨Shadow.empty tail,∅⟩) := by
    rw [← memo_logged_run id pk d (a pk),support_map]
    exact ⟨_,hz,rfl⟩
  have law := simulateQ_run_preservesInv (mixedTarget (tail := tail) id pk d)
    (fun st => st.pubState.law id pk) (target_preserves id pk d) _ _
    (Shadow.empty_law id pk tail) _ seen
  have b := end_bound id pk d key m sig s l h cover law
  simp only [StateT.run'_eq,Functor.map_map] at b
  rw [bind_pure_comp,Functor.map_map]
  exact b

end
end P521.Spec.SchnorrAdapter
