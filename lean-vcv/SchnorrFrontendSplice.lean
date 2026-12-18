import SchnorrWireExperiment
import SchnorrPhysical

/-! Compile the real frontend to the mixed raw-probe / public-tag
    signer interface. The only place the secret appears in the
    translation back to the split role world is the masked address
    and the scalar response. -/
namespace P521.Spec.SchnorrAdapter
open SchnorrCurve.Short256

open OracleComp OracleSpec SchnorrCurve SchnorrRoute Security

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

def askFull {tail : Nat} (raw : Bytes) : OracleComp (Mixed tail) (Raw tail) :=
  query (spec := Mixed tail) (.inl (.inr raw))

def askMemo {tail : Nat} (tag : Label) : OracleComp (Mixed tail) (Option Bytes) :=
  query (spec := Mixed tail) (.inr tag)

def boundedMask {tail : Nat} (u : Raw tail) : Mask :=
  ⟨rawPrefix u 66,prefix_size _ _ (by omega)⟩

def memoFrontend (id : String) (pk : PackedPoint) (tail : Nat) :
    QueryImpl (Wire tail) (StateT (State tail) (OracleComp (Mixed tail))) where
  toFun
  | .inl (.inl i) => liftM (query (spec := Mixed tail) (.inl (.inl i)) :
      OracleComp (Mixed tail) (Fin (i+1)))
  | .inl (.inr (raw,w)) => fun s => do
    let x ← askFull (tail := tail) raw
    return (rawPrefix x w.val,{s with rawLog := raw :: s.rawLog})
  | .inr ask => fun s => do
    let x ← askFull (tail := tail) (encodeCell id pk (.inl ask.1))
    let mask := boundedMask x
    let a ← askMemo (tail := tail) (mask,ask.2)
    return (a,recordSign s ask mask.val)

def restoreRoles (id : String) (pk : PackedPoint) (d : Scalar) (tail : Nat) :
    QueryImpl (Mixed tail) (OracleComp (PrefixWorld tail)) where
  toFun
  | .inl (.inl i) => liftM ((PrefixWorld tail).query (.inl i))
  | .inl (.inr x) => liftM ((PrefixWorld tail).query (.inr (false,x)))
  | .inr tag => do
    let secret := d.val
    let nx ← liftM ((PrefixWorld tail).query (.inr (true,privateAddr id pk secret tag)))
    let k := reducedChallenge nx.1
    let r := SchnorrCurve.encode (k • generator)
    let c ← liftM ((PrefixWorld tail).query (.inr (false,address id pk (tag.2,r))))
    return pack (round d k (first32 c.1))

private theorem compile_frontend_step (id : String) (pk : PackedPoint) (d : Scalar) (tail : Nat)
    (hd : d ≠ 0) (key : SchnorrCurve.encode (d • generator) = some pk)
    (q : (Wire tail).Domain) (s : State tail) :
    simulateQ (restoreRoles id pk d tail) ((memoFrontend id pk tail q).run s) =
      simulateQ (compilePrefix id pk tail) ((handleLogged id tail d pk q).run s) := by
  rcases q with ((i | ⟨x,w⟩) | ask)
  · simp [memoFrontend,restoreRoles,handleLogged,handleBody,compilePrefix]
  · simp only [memoFrontend,restoreRoles,handleLogged,handleBody,QueryImpl.mk_apply,StateT.run,
      compilePrefix,askFull,HasQuery.query,simulateQ_bind,simulateQ_spec_query,simulateQ_pure]
    rfl
  · simp only [memoFrontend,restoreRoles,handleLogged,QueryImpl.mk_apply,StateT.run,
      compilePrefix,askFull,askMemo,signLogged,askCell,askPrivate,HasQuery.query,
      simulateQ_bind,simulateQ_spec_query,simulateQ_pure,map_eq_bind_pure_comp,bind_assoc,pure_bind,
      Function.comp_def,address]
    apply bind_congr
    intro a
    rw [show (boundedMask a).val = maskDraw a.1 from prefix66 a]
    rw [← privateAddr_actual id pk d hd key ask (boundedMask a)]
    rw [show (boundedMask a).val = maskDraw a.1 from prefix66 a]
    rfl

-- Move a pure program translation through an adaptive state machine.
private theorem translate_state
    {ι κ τ S α : Type} {I : OracleSpec ι} {K : OracleSpec κ} {T : OracleSpec τ}
    (f : QueryImpl K (OracleComp T))
    (g : QueryImpl I (StateT S (OracleComp K)))
    (h : QueryImpl I (StateT S (OracleComp T)))
    (step : ∀ q s, simulateQ f ((g q).run s) = (h q).run s)
    (p : OracleComp I α) (s : S) :
    simulateQ f ((simulateQ g p).run s) = (simulateQ h p).run s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure,StateT.run_pure]
  | query_bind q k ih =>
    simp only [simulateQ_spec_query,StateT.run_bind,simulateQ_bind,step]
    apply bind_congr
    intro z
    exact ih z.1 z.2

theorem splice_frontend (id : String) (pk : PackedPoint) (d : Scalar) (tail : Nat)
    (hd : d ≠ 0) (key : SchnorrCurve.encode (d • generator) = some pk)
    {α : Type} (p : OracleComp (Wire tail) α) (s : State tail) :
    simulateQ (restoreRoles id pk d tail) ((simulateQ (memoFrontend id pk tail) p).run s) =
      simulateQ (compilePrefix id pk tail) ((simulateQ (handleLogged id tail d pk) p).run s) := by
  let target : QueryImpl (Wire tail) (StateT (State tail) (OracleComp (PrefixWorld tail))) :=
    ⟨fun t s => simulateQ (compilePrefix id pk tail) ((handleLogged id tail d pk t).run s)⟩
  rw [translate_state _ _ target (compile_frontend_step id pk d tail hd key) p s]
  exact (translate_state _ _ target (fun _ _ => rfl) p s).symm

/-- A private nonce uses a reweighted draw. A public challenge splits a uniform cell.
All other public cells keep their original distribution. -/
def reweightCell (id : String) (pk : PackedPoint) (t : Bool × Bytes) : Bool :=
  t.1 || (routeHashOnly id pk t.2).isSome

abbrev SplitCache (tail : Nat) := (TwoRoleOracle.Roles Bytes (Raw tail)).QueryCache

def reweighted (id : String) (pk : PackedPoint) (tail : Nat) :
    QueryImpl (PrefixWorld tail) (StateT (SplitCache tail) ProbComp) :=
  unifFwdImpl (TwoRoleOracle.Roles Bytes (Raw tail)) + (liftRawImpl tail (reweightCell id pk) (fun t => !t.1)).withCaching

private def projectRoles {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar)
    (s : SplitCache tail) : RoleState tail :=
  let secret := d.val
  ⟨⟨fun x => s (false,x)⟩,⟨fun t => s (true,privateAddr id pk secret t)⟩⟩

private theorem project_public {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar)
    (x : Bytes) (s : SplitCache tail) :
    rolePublic id pk x (projectRoles id pk d s) =
      Prod.map _root_.id (projectRoles id pk d) <$>
        ((liftRawImpl tail (reweightCell id pk) (fun t => !t.1)).withCaching (false,x)).run s := by
  let u := projectRoles id pk d s
  have get : u.pubBytes x = s (false,x) := rfl
  unfold rolePublic physicalRouter
  cases h : s (false,x) with
  | some r =>
    rw [QueryImpl.withCaching_run_some _ (get.trans h),QueryImpl.withCaching_run_some _ h,
      map_pure,map_pure]
    rfl
  | none =>
    rw [QueryImpl.withCaching_run_none _ (get.trans h),QueryImpl.withCaching_run_none _ h,
      Functor.map_map,Functor.map_map]
    have put (r : Raw tail) :
        projectRoles id pk d (s.cacheQuery (false,x) r) =
          ⟨u.pubBytes.cacheQuery x r,u.privBytes⟩ := by
      dsimp only [projectRoles]
      congr 1
      · apply QueryCache.ext
        intro y
        by_cases eq : y = x
        · subst y
          simp [QueryCache.cacheQuery_self]
        · simp [QueryCache.cacheQuery_of_ne,eq,u,projectRoles]
    simp only [Prod.map,id_eq,put,liftRawImpl,QueryImpl.mk_apply,
      reweightCell,Bool.false_or,Bool.not_false]
    rfl

private theorem project_private {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar)
    (tag : Label) (s : SplitCache tail) :
    rolePrivate tag (projectRoles id pk d s) =
      Prod.map _root_.id (projectRoles id pk d) <$>
        ((liftRawImpl tail (reweightCell id pk) (fun t => !t.1)).withCaching
          (true,privateAddr id pk d.val tag)).run s := by
  let u := projectRoles id pk d s
  let f := privateAddr id pk d.val
  have get : u.privBytes tag = s (true,f tag) := rfl
  unfold rolePrivate
  cases h : s (true,f tag) with
  | some r =>
    rw [QueryImpl.withCaching_run_some _ (get.trans h),QueryImpl.withCaching_run_some _ h,
      map_pure,map_pure]
    rfl
  | none =>
    rw [QueryImpl.withCaching_run_none _ (get.trans h),QueryImpl.withCaching_run_none _ h,
      Functor.map_map,Functor.map_map]
    have put (r : Raw tail) :
        projectRoles id pk d (s.cacheQuery (true,f tag) r) =
          ⟨u.pubBytes,u.privBytes.cacheQuery tag r⟩ := by
      dsimp only [projectRoles]
      congr 1
      · apply QueryCache.ext
        intro t
        by_cases eq : t = tag
        · subst t
          simp [f,QueryCache.cacheQuery_self]
        · have ne : f t ≠ f tag := fun same => eq (privateAddr_inj _ _ _ same)
          simp [QueryCache.cacheQuery_of_ne,eq,u,projectRoles,show
            privateAddr id pk d.val t ≠ f tag from ne]
    simp only [Prod.map,id_eq,put,liftRawImpl,QueryImpl.mk_apply,
      reweightCell,Bool.true_or,Bool.not_true, Bool.false_eq_true,ite_false]
    rfl

private theorem project_step {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar)
    (q : (Mixed tail).Domain) (s : SplitCache tail) :
    (roleImpl id pk d q).run (projectRoles id pk d s) =ᵈ
      Prod.map _root_.id (projectRoles id pk d) <$>
        (simulateQ (reweighted id pk tail) (restoreRoles id pk d tail q)).run s := by
  rcases q with ((i | x) | tag)
  · simp only [roleImpl,restoreRoles,reweighted,QueryImpl.mk_apply,simulateQ_spec_query]
    change (fun c => (c,projectRoles id pk d s)) <$> ($[0..i] : ProbComp (Fin (i+1))) =ᵈ _
    exact EvalDistEq.rfl
  · simp only [roleImpl,restoreRoles,reweighted,QueryImpl.mk_apply,simulateQ_spec_query,
      QueryImpl.add_apply_inr]
    change rolePublic id pk x (projectRoles id pk d s) =ᵈ _
    rw [project_public]
  · simp only [roleImpl,restoreRoles,reweighted,QueryImpl.mk_apply,simulateQ_spec_query,
      QueryImpl.add_apply_inr,simulateQ_bind,simulateQ_pure,StateT.run_bind,StateT.run_pure]
    change roleSign id pk d tag (projectRoles id pk d s) =ᵈ _
    unfold roleSign
    rw [project_private]
    simp only [bind_map_left,Prod.map,id_eq,project_public,map_bind,map_pure]
    exact EvalDistEq.rfl

/-- Project the full split cache onto the signer's public tags and keep
the result and both logs through adaptive calls. -/
theorem restored_run_memo {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar)
    {α : Type} (p : OracleComp (Mixed tail) α) :
    (simulateQ (reweighted id pk tail) (simulateQ (restoreRoles id pk d tail) p)).run' ∅ =ᵈ
      (simulateQ (mixedTarget id pk d) p).run' ⟨Shadow.empty tail,∅⟩ := by
  have h := evalDistEq_simulateQ_run_map (roleImpl id pk d)
    (QueryImpl.compose (reweighted id pk tail) (restoreRoles id pk d tail))
    (projectRoles id pk d) (project_step id pk d) p ∅
  rw [QueryImpl.simulateQ_compose] at h
  have a := h.symm.map Prod.fst
  have b := (role_run_memo id pk d p).map Prod.fst
  simp only [Functor.map_map,Prod.map,id_eq] at a b
  simp only [StateT.run'_eq]
  exact a.trans b

def memoVerify {tail : Nat} (id : String) (pk : PackedPoint) (m : Msg) (sig : Bytes) :
    OracleComp (Mixed tail) Bool :=
  match unpack sig with
  | some (some r,z) => do
    let e ← askFull (address id pk (m,some r))
    return proto.verify (point pk) (some r) (first32 e.1) z
  | _ => pure false

def memoGame (id : String) (pk : PackedPoint) (tail : Nat) (a : WireAdversary tail) :
    OracleComp (Mixed tail) (Bool × DynamicLog) := do
  let ((m,sig),s) ← (simulateQ (memoFrontend id pk tail) (a pk)).run (State.empty tail)
  let ok ← memoVerify id pk m sig
  return (decide (m ∉ s.seen) && ok,⟨s.auxLog,s.rawLog⟩)

private theorem restore_verify {tail : Nat} (id : String) (pk : PackedPoint) (d : Scalar)
    (m : Msg) (sig : Bytes) :
    simulateQ (restoreRoles id pk d tail) (memoVerify id pk m sig) =
      simulateQ (compilePrefix id pk tail) (verifyBody pk m sig) := by
  unfold memoVerify verifyBody
  cases unpack sig with
  | none => simp only [simulateQ_pure]
  | some t =>
    rcases t with ⟨_ | r,z⟩
    · simp only [simulateQ_pure]
    · simp only [askFull,askCell,HasQuery.query,simulateQ_bind,simulateQ_pure,
        simulateQ_spec_query,restoreRoles,compilePrefix,bind_map_left,address]
      rfl

/-- The reweighted split byte experiment has the memoized experiment's
joint law of success and overlap evidence, including the verifier read. -/
theorem byteGame_reweighted_memo (id : String) (pk : PackedPoint) (tail : Nat) (d : Scalar)
    (hd : d ≠ 0) (key : SchnorrCurve.encode (d • generator) = some pk)
    (a : WireAdversary tail) :
    (simulateQ (reweighted id pk tail) (byteGame id pk tail d a)).run' ∅ =ᵈ
      (simulateQ (mixedTarget id pk d) (memoGame id pk tail a)).run' ⟨Shadow.empty tail,∅⟩ := by
  have h : simulateQ (restoreRoles id pk d tail) (memoGame id pk tail a) =
      byteGame id pk tail d a := by
    simp only [memoGame,byteGame,frontendGame,simulateQ_bind,simulateQ_pure,
      splice_frontend id pk d tail hd key,restore_verify]
  rw [← h]
  exact restored_run_memo id pk d _

end
end P521.Spec.SchnorrAdapter
