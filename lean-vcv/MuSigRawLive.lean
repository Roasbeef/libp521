import MuSigRawFork
import MuSigExtensions

/-!
Share the byte table among the peer, signer and verifier. The signer
can also use it for both nonce slots. Roster construction
and the nonce binding coefficient still use the fixed profile.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge

open OracleComp OracleSpec SchnorrCurve FiatShamir AggregateFork
open scoped ENNReal
open SchnorrCurve.Short256 (E)
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

local instance : UniformAnswerMeasure (Unit →ₒ E) :=
  UniformAnswerMeasure.ofFiniteNonempty _

variable {tail : Nat} {sp : Profile}

def rawPrefix (v : Raw tail) (len : Nat) : Bytes :=
  ((be 32 v.1.val ++ be 34 v.2.1.val) ++ be tail v.2.2.val).extract 0 len

def noncePrefix (v : Raw tail) : Draw :=
  wideIndex ⟨be 32 v.1.val ++ be 34 v.2.1.val, by simp [be]⟩

private theorem firstBytes (a b : Bytes) (len : Nat) (h : a.size = len) :
    (a ++ b).extract 0 len = a := by
  rw [← h, Array.extract_append_left]
  exact Array.extract_eq_self_of_le le_rfl

theorem scalarPrefix (v : Raw tail) : rawPrefix v 66 = be 66 (noncePrefix v).val := by
  rw [rawPrefix, firstBytes _ _ _ (by simp [be])]
  exact (congrArg Subtype.val (wideBytes_index
    ⟨be 32 v.1.val ++ be 34 v.2.1.val, by simp [be]⟩)).symm

private theorem shortPrefix (v : Raw tail) : rawPrefix v 32 = be 32 v.1.val := by
  rw [rawPrefix, Array.append_assoc, firstBytes _ _ _ (by simp [be])]

/-- A prefix query does not change the requested length encoded in
    the input. Peers may also inspect the entire bounded response. -/
def prefixAt (tail : Nat) (x : Bytes) (len : Fin (66+tail+1)) :
    OracleComp (Source tail) Bytes :=
  (fun v : Raw tail => rawPrefix v len.val) <$>
    (liftM ((Source tail).query (.inr x)) : OracleComp (Source tail) _)

theorem ask_prefix (id : String) (tail : Nat) (h : Cell) :
    ask id tail h = (fun b => (⟨num b % 2^256, Nat.mod_lt _ (by decide)⟩ : E)) <$>
      prefixAt tail (address id h) ⟨32,by omega⟩ := by
  rw [ask,prefixAt,Functor.map_map]
  have eq : (fun v : Raw tail => v.1) =
      (fun b => (⟨num b % 2^256, Nat.mod_lt _ (by decide)⟩ : E)) ∘
        (fun v : Raw tail => rawPrefix v 32) := by
    funext v
    apply Fin.ext
    simp only [Function.comp_apply,shortPrefix,Triple.num_be 32 _ v.1.isLt,
      Nat.mod_eq_of_lt v.1.isLt]
  rw [eq]
  rfl

/-- Signing and verification always supply both coordinates. The
    unused cases have the same answer as in the fixed handler. -/
def view (id : String) (tail : Nat) : QueryImpl World (OracleComp (Source tail)) where
  toFun
  | .inl i => liftM ((Source tail).query (.inl i))
  | .inr (m,some k,some r) => ask id tail (m,k,r)
  | .inr _ => pure (0 : E)

theorem signing_read (sp : Profile) (tail : Nat) (m : Bytes) (k r : PackedPoint) :
    simulateQ (view sp.id tail) (read sp k.val m r.val) = ask sp.id tail (m,k,r) := by
  simp [read,SchnorrAdapter.decode_ok,view]

theorem verification_read (id : String) (tail : Nat) {pk : Bytes}
    (c : Option (Candidate sp pk)) :
    simulateQ (view id tail) (check c) = verifyBytes id tail c := by
  cases c <;> simp [check,verifyBytes,view,ask]

private theorem view_cost (id : String) (tail : Nat) {α : Type} (p : OracleComp World α)
    (q : Nat) (cost : nmaHashQueryBound Bytes p q) :
    (simulateQ (view id tail) p).IsQueryBoundP (charge id tail) q := by
  unfold nmaHashQueryBound at cost
  apply cost.simulateQ_of_step
  · rintro (i | ⟨m,k,r⟩) hi
    · contradiction
    · cases k <;> cases r <;> simp [view,ask,charge,chargeRaw]
  · rintro (i | h) hi
    · simp [view,charge,chargeRaw]
    · exact (hi rfl).elim

variable {σ : Type}

/-- The peer chooses its own private memory type. It sees only the
    public history, its own memory and the answers to its queries. -/
structure Peer (sp : Profile) (tail : Nat) (σ : Type) where
  initial : σ
  act : History → σ → OracleComp (Source tail) (Command × σ)
  output : History → σ → OracleComp (Source tail) Target
  built : ∀ log mem g i m next, (Command.begin g i m,next) ∈ support (act log mem) →
    roster sp g.keys = some g

def Peer.bounded (a : Peer sp tail σ) (q qOut : Nat) : Prop :=
  (∀ log mem, (a.act log mem).IsQueryBoundP (charge sp.id tail) q) ∧
  (∀ log mem, (a.output log mem).IsQueryBoundP (charge sp.id tail) qOut)

/-- A query for another purpose or encoded output length cannot
    consume a challenge slot, even with an arbitrary payload. -/
theorem other_domain (id label : String) (width : Nat) (parts : List Bytes)
    (short : (text label).size < 2^64) (fits : width < 2^64)
    (away : label ≠ "schnorr/challenge" ∨ width ≠ 32) :
    route id (Security.query id width label parts) = none := by
  cases h : route id (Security.query id width label parts) with
  | none => rfl
  | some c =>
    have same := route_sound h
    unfold address at same
    have eq := domain_inj short (by decide) fits (by decide) same.symm
    exact (away.elim (fun ne => ne eq.1) (fun ne => ne eq.2)).elim

/-- The separate cache recovers the earlier nonce experiment. In shared
    mode every nonce and challenge request goes to the peer's byte table. -/
inductive NonceSource where
  | separate (algorithm : NonceAlgorithm)
  | shared

def nonceDraw (tail : Nat) (id : String) (m : Option Bytes) (j : Slot) (parts : List Bytes) :
    OracleComp (Source tail) Draw :=
  noncePrefix <$>
    (liftM ((Source tail).query (.inr (Security.query id 66 (label m j) parts))) :
      OracleComp (Source tail) _)

theorem nonce_cost (tail : Nat) (id : String) (m : Option Bytes) (j : Slot) (parts : List Bytes) :
    (nonceDraw tail id m j parts).IsQueryBoundP (charge id tail) 0 := by
  have away := other_domain id (label m j) 66 parts
    (by cases m <;> cases j <;> simp only [label] <;> decide) (by decide)
    (.inl (by cases m <;> cases j <;> simp only [label] <;> decide))
  simp [nonceDraw,charge,chargeRaw,onCell,away]

-- Publishing before roster selection uses two additional addresses.
-- Neither can be a roster-bound nonce, even for arbitrary input fields.
theorem early_separate (id : String) (second : Bool) (m : Option Bytes)
    (slot : Slot) (xs ys : List Bytes) :
    Security.query id 66 (earlyLabel second) xs ≠
      Security.query id 66 (label m slot) ys := by
  intro same
  have lhs : (text (earlyLabel second)).size < 2^64 := by cases second <;> decide
  have rhs : (text (label m slot)).size < 2^64 := by cases m <;> cases slot <;> simp only [label] <;> decide
  have eq := (domain_inj lhs rhs (by decide) (by decide) same).1
  have ne : earlyLabel second ≠ label m slot := by
    cases second <;> cases m <;> cases slot <;> simp only [label] <;> decide
  exact ne eq

-- This is a routing fact. The live game still creates roster-bound handles.
theorem early_route (id : String) (second : Bool) (parts : List Bytes) :
    route id (Security.query id 66 (earlyLabel second) parts) = none :=
  other_domain id _ 66 parts (by cases second <;> decide) (by decide)
    (.inl (by cases second <;> decide))

private instance validSession (s : Session) : Decidable s.valid := by
  unfold Session.valid
  infer_instance

/-- Keep the nonce cache in State untouched. The surrounding byte
    oracle remembers both answers, even when a residue is zero. -/
def install (st : State) : Option Secrets → Reply × State
  | none => (.rejected,st)
  | some t => (.began st.handles.length t.pair,{st with handles := st.handles ++ [some t]})

def beginShared (tail : Nat) (id : String) (d : Nat) (g : Roster) (i : Nat)
    (m : Option Bytes) (st : State) : OracleComp (Source tail) (Reply × State) :=
  match st.seeds with
  | [] => pure (.rejected,st)
  | u :: more => do
    let s : Session := ⟨g,i,d,m,be 32 u.val⟩
    let next := {st with seeds := more}
    if s.valid then
      let x ← nonceDraw tail id m .first s.fields
      let y ← nonceDraw tail id m .second s.fields
      return install next (sampled s x y)
    else return (.rejected,next)

theorem begin_cost (tail : Nat) (id : String) (d : Nat) (g : Roster) (i : Nat)
    (m : Option Bytes) (st : State) :
    (beginShared tail id d g i m st).IsQueryBoundP (charge id tail) 0 := by
  unfold beginShared
  split
  · simp
  dsimp only
  split
  · apply isQueryBoundP_bind (m := 0) (nonce_cost _ _ _ _ _)
    intro x _
    apply isQueryBoundP_bind (m := 0) (nonce_cost _ _ _ _ _)
    simp
  · simp

def respond (tail : Nat) (nonce : NonceSource) (sp : Profile) (d : Nat)
    (cmd : Command) (st : State) : OracleComp (Source tail) (Reply × State) :=
  match nonce, cmd with
  | .separate alg, _ => simulateQ (view sp.id tail) (execute alg sp d cmd st)
  | .shared, .begin g i m => beginShared tail sp.id d g i m st
  | .shared, .probe m j parts => do
    let x ← nonceDraw tail sp.id m j parts
    return (.answer (be 66 x.val),st)
  | .shared, .finish .. => simulateQ (view sp.id tail) (execute run sp d cmd st)

theorem respond_cost (tail : Nat) (nonce : NonceSource) (sp : Profile) (d : Nat)
    (cmd : Command) (st : State) :
    (respond tail nonce sp d cmd st).IsQueryBoundP (charge sp.id tail) 1 := by
  cases nonce with
  | separate alg => exact view_cost _ _ _ _ (execute_cost alg sp d cmd st)
  | shared =>
    cases cmd with
    | begin g i m => exact (begin_cost tail sp.id d g i m st).mono (by decide)
    | probe m j parts =>
      simp only [respond,bind_pure_comp,isQueryBoundP_map_iff]
      exact (nonce_cost tail sp.id m j parts).mono (by decide)
    | finish h m pairs => exact view_cost _ _ _ _ (execute_cost run sp d (.finish h m pairs) st)

/-- Reuse the same slot, seed and share checks as the scalar game. -/
def sessions (nonce : NonceSource) (sp : Profile) (d : Nat) (a : Peer sp tail σ) :
    Nat → History → σ → State → OracleComp (Source tail) (History × σ)
  | 0, log, mem, _ => pure (log,mem)
  | steps+1, log, mem, st => do
    let (cmd,mem') ← a.act log mem
    let u ← simulateQ (view sp.id tail) (liftComp ($ᵗ Seed : ProbComp Seed) World)
    let (r,next) ← respond tail nonce sp d cmd {st with seeds := [u]}
    sessions nonce sp d a steps ((cmd,r) :: log) mem' next

def submit (nonce : NonceSource) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Peer sp tail σ) (steps : Nat) : ByteProgram tail sp (pack (base d.val.val)) := do
  let (log,mem) ← sessions nonce sp d.val.val a steps [] a.initial ⟨∅,[],[]⟩
  let out ← a.output log mem
  return parse sp (pack (base d.val.val)) scope log out

private theorem sessions_cost (nonce : NonceSource) (sp : Profile) (d : Nat) (a : Peer sp tail σ)
    (steps q : Nat) (cost : ∀ log mem, (a.act log mem).IsQueryBoundP (charge sp.id tail) q)
    (log : History) (mem : σ) (st : State) :
    (sessions nonce sp d a steps log mem st).IsQueryBoundP (charge sp.id tail) (steps*(q+1)) := by
  induction steps generalizing log mem st with
  | zero => simp [sessions]
  | succ steps ih =>
    rw [sessions,Nat.succ_mul,show steps*(q+1)+(q+1) = q+(0+(1+steps*(q+1))) by omega]
    apply isQueryBoundP_bind (cost log mem)
    rintro ⟨cmd,mem'⟩ _
    apply isQueryBoundP_bind (view_cost _ _ _ _ (nmaHashQueryBound_liftComp_zero Bytes _))
    intro u _
    apply isQueryBoundP_bind (respond_cost _ _ _ _ _ _)
    rintro ⟨r,next⟩ _
    exact ih _ _ _

theorem submit_cost (nonce : NonceSource) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Peer sp tail σ) (steps q qOut : Nat) (cost : a.bounded q qOut) :
    (submit nonce sp d scope a steps).IsQueryBoundP (charge sp.id tail) (steps*(q+1)+qOut) := by
  apply isQueryBoundP_bind (sessions_cost _ _ _ _ _ _ cost.1 _ _ _)
  rintro ⟨log,mem⟩ _
  simp only [bind_pure_comp,isQueryBoundP_map_iff]
  exact cost.2 log mem

/-- Keep the actual byte cache and the fork's scalar table between
    sessions and the peer's final output. Both belong to one run. -/
def historyOf (nonce : NonceSource) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Peer sp tail σ) (steps : Nat) (x : Trace) : Prop :=
  ∃ past memory, ∃ c : Candidate sp (pack (base d.val.val)), ∃ s t next last e,
    (((past,memory),s),t) ∈ support ((simulateQ handler ((simulateQ (adapter sp.id tail)
      (sessions nonce sp d.val.val a steps [] a.initial ⟨∅,[],[]⟩)).run ∅)).run (∅,[])) ∧
    ((c.target,next),last) ∈ support ((simulateQ handler ((simulateQ (adapter sp.id tail)
      (a.output past memory)).run s)).run t) ∧
    unused scope past c ∧
    x.forgery = (c.message,(some c.key,some c.nonce),⟨some c.keys,some c.key,c.s⟩) ∧
    (e,(x.roCache,x.queryLog)) ∈ support
      ((Fork.roImpl Bytes Commitment E x.target).run last)

private theorem recover (nonce : NonceSource) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Peer sp tail σ) (steps : Nat) (x : Trace)
    (mem : x ∈ support (main (wrap (compile sp.id (submit nonce sp d scope a steps)))))
    (valid : x.verified = true) : historyOf nonce sp d scope a steps x := by
  unfold main Fork.runTrace at mem
  obtain ⟨z,hz,rest⟩ := mem_support_bind_peel _ _ mem
  obtain rfl := eq_of_mem_support_pure _ rest
  simp only [wrap,compile,submit,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,
    bind_map_left,bind_assoc,pure_bind] at hz
  obtain ⟨⟨⟨⟨past,memory⟩,s⟩,t⟩,hp,rest⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨⟨⟨out,next⟩,last⟩,ho,rest⟩ := mem_support_bind_peel _ _ rest
  cases parsed : parse sp (pack (base d.val.val)) scope past out with
  | none =>
    simp only [parsed,simulateQ_pure,StateT.run_pure] at rest
    obtain rfl := eq_of_mem_support_pure _ rest
    simp only at valid
    split at valid <;> contradiction
  | some c =>
    simp only [parsed,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,
      simulateQ_spec_query,QueryImpl.add_apply_inr] at rest
    obtain ⟨⟨e,final⟩,he,done⟩ := mem_support_bind_peel _ _ rest
    obtain rfl := eq_of_mem_support_pure _ done
    obtain ⟨bytes,free⟩ := parse_exact parsed
    exact ⟨past,memory,c,s,t,next,last,e,hp,bytes.symm ▸ ho,free,rfl,he⟩

theorem raw_live_bound (nonce : NonceSource) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Peer sp tail σ) (steps q qOut : Nat) (budget : a.bounded q qOut) :
    let p := submit nonce sp d scope a steps
    let queries := steps*(q+1)+qOut
    let ε := Pr{let b ← game sp.id p}[b = true]
    ε * (ε / (queries + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤
      Pr{let result ← replay (wrap (compile sp.id p)) queries}[success result ∧
        ∃ x y, result = some (x,y) ∧ historyOf nonce sp d scope a steps x ∧
          historyOf nonce sp d scope a steps y] := by
  intro p queries ε
  refine (byte_bound sp.id p queries (submit_cost _ _ _ _ _ _ _ _ budget)).trans
    (prEvent_mono_of_support _ _ _ ?_)
  rintro _ mem ⟨ok,x,y,rfl,_⟩
  let first := main (wrap (compile sp.id p))
  obtain ⟨path,i,loc,second,_,hx,_,_,hy,rfl,rfl⟩ :=
    contextFork_success first (nmaForkBudget queries) (.inr ()) (select queries) mem
  have good (path : PFunctor.FreeM.Path first)
      (sel : select queries (PFunctor.FreeM.output _ path) = some i) :
      historyOf nonce sp d scope a steps (PFunctor.FreeM.output _ path) := by
    apply recover _ _ _ _ _ _ _ _ (Fork.verified_of_forkPoint_eq_some Bytes sel)
    have reach := mem_support_replayFirstPath first path
    have image := Set.mem_image_of_mem (PFunctor.FreeM.output first) reach
    rw [← support_map,map_output_replayFirstPath] at image
    exact image
  exact ⟨ok,_,_,rfl,good path hx,good second.path hy⟩

/-- A scalar-only player needs no extra private memory. -/
def fromPlayer (tail : Nat) (a : Player sp) : Peer sp tail Unit where
  initial := ()
  act log _ := (fun cmd => (cmd,())) <$> simulateQ (view sp.id tail) (a.act log)
  output log _ := simulateQ (view sp.id tail) (a.output log)
  built log _ g i m _ mem := by
    obtain ⟨cmd,hc,eq⟩ := mem_support_map_peel _ _ mem
    have h := support_simulateQ_subset _ _ hc
    have same : Command.begin g i m = cmd := congrArg Prod.fst eq
    exact a.built log g i m (same.symm ▸ h)

private theorem sessions_view (nonce : NonceAlgorithm) (sp : Profile) (d : Nat)
    (tail : Nat) (a : Player sp) (steps : Nat) (log : History) (mem : Unit) (st : State) :
    sessions (.separate nonce) sp d (fromPlayer tail a) steps log mem st =
      (fun past => (past,())) <$> simulateQ (view sp.id tail) (interact nonce sp d a steps log st) := by
  induction steps generalizing log st with
  | zero => simp [sessions,interact]
  | succ steps ih =>
    rw [sessions,interact,simulateQ_bind,map_bind]
    simp only [fromPlayer,bind_map_left,respond]
    apply bind_congr
    intro cmd
    rw [simulateQ_bind,map_bind]
    apply bind_congr
    intro u
    rw [simulateQ_bind,map_bind]
    apply bind_congr
    rintro ⟨r,next⟩
    exact ih _ _

theorem submit_view (nonce : NonceAlgorithm) (sp : Profile) (d : Forgery.Key)
    (scope : Scope) (tail : Nat) (a : Player sp) (steps : Nat) :
    (submit (.separate nonce) sp d scope (fromPlayer tail a) steps >>= verifyBytes sp.id tail) =
      simulateQ (view sp.id tail) (program nonce sp d scope a steps >>= check) := by
  rw [submit,sessions_view,program,simulateQ_bind,simulateQ_bind]
  simp only [bind_map_left,bind_assoc,pure_bind,simulateQ_bind,simulateQ_pure,verification_read,fromPlayer]

def streamHandler (stream : Bytes → Raw tail) : QueryImpl (Source tail) ProbComp where
  toFun
  | .inl i => liftM (unifSpec.query i)
  | .inr x => pure (stream x)

def streamProfile (id : String) (stream : Bytes → Raw tail) : Profile :=
  ⟨id,fun x len => rawPrefix (stream x) len⟩

theorem view_fixed (id : String) (stream : Bytes → Raw tail) {α : Type}
    (p : OracleComp World α) :
    simulateQ (streamHandler stream) (simulateQ (view id tail) p) =
      simulateQ (fixed (streamProfile id stream)) p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind i cont ih =>
    simp only [simulateQ_bind,simulateQ_spec_query]
    have eq : simulateQ (streamHandler stream) (view id tail i) = fixed (streamProfile id stream) i := by
      rcases i with i | ⟨m,k,r⟩
      · simp [streamHandler,view,fixed]
      cases k <;> cases r <;> simp [streamHandler,view,fixed,ask_prefix,prefixAt]
      rfl
    rw [eq]
    exact bind_congr ih

/-- A reference execution calls the draft's start and attempt. A probe
    asks the same fixed profile for the exact framed input. -/
def directNonce : NonceAlgorithm := fun sp s cache =>
  pure (start sp s.group s.index s.secret s.message s.fresh,cache)

def directStep (sp : Profile) (d : Nat) (cmd : Command) (st : State) : ProbComp (Reply × State) :=
  match cmd with
  | .probe m j parts => pure (.answer (sp.expand (Security.query sp.id 66 (label m j) parts) 66),st)
  | _ => step directNonce sp d cmd st

private theorem draw_fixed (stream : Bytes → Raw tail) (id : String)
    (m : Option Bytes) (j : Slot) (parts : List Bytes) :
    simulateQ (streamHandler stream) (nonceDraw tail id m j parts) =
      pure (noncePrefix (stream (Security.query id 66 (label m j) parts))) := by
  simp [nonceDraw,streamHandler]

theorem shared_step_fixed (id : String) (stream : Bytes → Raw tail) (d : Nat)
    (cmd : Command) (st : State) :
    let sp := streamProfile id stream
    simulateQ (streamHandler stream) (respond tail .shared sp d cmd st) =
      directStep sp d cmd st := by
  intro sp
  cases cmd with
  | probe m j parts =>
    simp only [respond,directStep,simulateQ_bind,draw_fixed,pure_bind,simulateQ_pure]
    simp [sp,streamProfile,scalarPrefix]
  | finish h m pairs =>
    change simulateQ _ (simulateQ (view id tail) (execute run sp d (.finish h m pairs) st)) = _
    rw [view_fixed,execute_fixed]
    rfl
  | begin g i m =>
    cases hs : st.seeds with
    | nil => simp [respond,beginShared,directStep,step,hs]
    | cons u more =>
      let s : Session := ⟨g,i,d,m,be 32 u.val⟩
      by_cases valid : s.valid
      · have same := start_eq_sampled sp valid (noncePrefix (stream (s.request id .first)))
          (noncePrefix (stream (s.request id .second)))
          (by simp [sp,streamProfile,scalarPrefix])
          (by simp [sp,streamProfile,scalarPrefix])
        dsimp only [s] at valid same
        simp only [respond,beginShared,directStep,step,hs,valid,ite_true,simulateQ_bind,
          draw_fixed,pure_bind,simulateQ_pure,directNonce,same]
        simp only [Session.request,show sp.id = id from rfl]
        split <;> rename_i h <;> rw [h] <;> rfl
      · dsimp only [s] at valid
        simp [respond,beginShared,directStep,step,hs,valid]

/-- Replay an adaptive peer against the draft, with the same fixed
    stream for its private reads and all protocol computations. -/
def directSessions (id : String) (stream : Bytes → Raw tail) (d : Nat)
    (a : Peer (streamProfile id stream) tail σ) :
    Nat → History → σ → State → ProbComp (History × σ)
  | 0, log, mem, _ => pure (log,mem)
  | steps+1, log, mem, st => do
    let (cmd,mem') ← simulateQ (streamHandler stream) (a.act log mem)
    let u ← $ᵗ Seed
    let (r,next) ← directStep (streamProfile id stream) d cmd {st with seeds := [u]}
    directSessions id stream d a steps ((cmd,r) :: log) mem' next

theorem shared_sessions_fixed (id : String) (stream : Bytes → Raw tail) (d : Nat)
    (a : Peer (streamProfile id stream) tail σ) (steps : Nat)
    (log : History) (mem : σ) (st : State) :
    simulateQ (streamHandler stream)
      (sessions .shared (streamProfile id stream) d a steps log mem st) =
        directSessions id stream d a steps log mem st := by
  induction steps generalizing log mem st with
  | zero => simp [sessions,directSessions]
  | succ steps ih =>
    rw [sessions,directSessions,simulateQ_bind]
    apply bind_congr
    rintro ⟨cmd,mem'⟩
    have coins : simulateQ (streamHandler stream)
        (simulateQ (view id tail) (liftComp ($ᵗ Seed : ProbComp Seed) World)) =
        ($ᵗ Seed : ProbComp Seed) := by
      rw [view_fixed,fixed,QueryImpl.simulateQ_add_liftComp_left,simulateQ_ofLift_eq_self]
    rw [simulateQ_bind]
    change (simulateQ _ (simulateQ (view id tail) _) >>= _) = _
    rw [coins]
    apply bind_congr
    intro u
    rw [simulateQ_bind,shared_step_fixed]
    apply bind_congr
    rintro ⟨r,next⟩
    exact ih _ _ _

/-- The equality covers the peer's final private reads, the freshness
    check and the verifier. All of them use the same fixed stream. -/
theorem shared_trial (id : String) (stream : Bytes → Raw tail) (d : Forgery.Key)
    (scope : Scope) (a : Peer (streamProfile id stream) tail σ) (steps : Nat) :
    let sp := streamProfile id stream
    simulateQ (streamHandler stream)
      (submit .shared sp d scope a steps >>= verifyBytes id tail) = (do
        let (log,mem) ← directSessions id stream d.val.val a steps [] a.initial ⟨∅,[],[]⟩
        let out ← simulateQ (streamHandler stream) (a.output log mem)
        simulateQ (fixed sp) (check (parse sp (pack (base d.val.val)) scope log out))) := by
  intro sp
  rw [submit,bind_assoc,simulateQ_bind,shared_sessions_fixed]
  apply bind_congr
  rintro ⟨log,mem⟩
  simp only [bind_assoc,pure_bind,simulateQ_bind]
  apply bind_congr
  intro out
  rw [← verification_read,view_fixed]

/-- This equality is pointwise in the entire stream. It makes no
    distributional assumption about a concrete XOF. -/
theorem raw_trial (id : String) (stream : Bytes → Raw tail)
    (nonce : NonceAlgorithm) (scope : Scope) (steps : Nat)
    (d : Forgery.Key) (plan : Plan (streamProfile id stream)) :
    let sp := streamProfile id stream
    simulateQ (streamHandler stream)
      (submit (.separate nonce) sp d scope (fromPlayer tail (plain plan)) steps >>= verifyBytes sp.id tail) =
        Forgery.trial sp nonce scope steps (d,plan) := by
  intro sp
  rw [submit_view]
  change simulateQ _ (simulateQ (view id tail) _) = _
  rw [view_fixed,trial_fixed]

open MeasureTheory

abbrev BoundedPeer (sp : Profile) (tail q qOut : Nat) (σ : Type) :=
  {a : Peer sp tail σ // a.bounded q qOut}

def drawPeer (keys : ProbComp Forgery.Key) {q qOut : Nat}
    (choose : Bytes → ProbComp (BoundedPeer sp tail q qOut σ)) :
    ProbComp (Forgery.Key × BoundedPeer sp tail q qOut σ) := do
  let d ← keys
  let a ← choose (pack (base d.val.val))
  return (d,a)

/-- Use the same key and private setup for the two paths. Apply
    Jensen directly to the per-setup probability of success. -/
theorem raw_averaged_bound (nonce : NonceSource) (sp : Profile) (scope : Scope)
    (steps q qOut : Nat) (keys : ProbComp Forgery.Key)
    (choose : Bytes → ProbComp (BoundedPeer sp tail q qOut σ)) :
    letI : MeasurableSpace (Forgery.Key × BoundedPeer sp tail q qOut σ) := ⊤
    let queries := steps*(q+1)+qOut
    let p := fun x : Forgery.Key × BoundedPeer sp tail q qOut σ =>
      submit nonce sp x.1 scope x.2.val steps
    let ε := (∫⁻ x, Pr{let b ← game sp.id (p x)}[b = true] ∂𝒟[drawPeer keys choose])
    ε * (ε / (queries + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤
      ∫⁻ x, Pr{let result ← replay (wrap (compile sp.id (p x))) queries}[success result ∧
        ∃ u v, result = some (u,v) ∧ historyOf nonce sp x.1 scope x.2.val steps u ∧
          historyOf nonce sp x.1 scope x.2.val steps v] ∂𝒟[drawPeer keys choose] := by
  let : MeasurableSpace (Forgery.Key × BoundedPeer sp tail q qOut σ) := ⊤
  intro queries p ε
  let acc := fun x => Pr{let b ← game sp.id (p x)}[b = true]
  exact OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete (drawPeer keys choose)
    acc _ _ _ (fun _ => prEvent_le_one _)
    (fun x => raw_live_bound nonce sp x.1 scope x.2.val steps q qOut x.2.property)

end
end P521.Spec.Security.MuSig.Live.RawChallenge
