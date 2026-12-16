import MuSigRawLive

/-!
Alice publishes a reservation before Bob chooses an ordered roster,
additive tweaks, a position or a message. Bob can interleave handles
and read the same byte table as Alice and the verifier. The roster
and binding hashes still use the fixed profile.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge.Reservations

open OracleComp OracleSpec SchnorrCurve FiatShamir AggregateFork
open SchnorrRoute (Raw)
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {tail : Nat} {σ : Type}

structure Context where
  keys : List Bytes
  tweaks : List Bytes

/-- The final aggregate key includes every tweak. The signer uses the
    original individual weights. Only the combiner needs the offset. -/
def build (sp : Profile) (ctx : Context) : Option Roster := do
  let g ← roster sp ctx.keys
  let (adjusted,_) ← applyTweaks g ctx.tweaks
  return adjusted

inductive Move where
  | publish
  | bind (h : Nat) (ctx : Context) (i : Nat) (bound : Option Bytes)
  | sign (h : Nat) (m : Bytes) (pairs : List Bytes)

inductive Event where
  | published (h : Nat) (pair : Bytes)
  | bound
  | released (h : Nat) (key message share : Bytes)
  | rejected

abbrev Log := List (Move × Event)

inductive Entry where
  | pending (r : Reservation)
  | ready (t : Secrets)
  | spent

abbrev Book := List Entry

def publish (book : Book) : Option Reservation → Event × Book
  | none => (.rejected,book)
  | some r =>
    let pair := pack (base r.first) ++ pack (base r.second)
    (.published book.length pair,book ++ [.pending r])

/-- A malformed context fails before Claim. Once Claim runs, even a
    wrong position spends the pending reservation. A second Claim
    cannot overwrite a session that already owns its pair. -/
def bindPair (sp : Profile) (book : Book) (h : Nat) (ctx : Context) (i : Nat)
    (bound : Option Bytes) : Event × Book :=
  match book[h]?, build sp ctx with
  | some (.pending r), some g =>
    match (claim (some r) g i bound).2 with
    | none => (.rejected,book.set h .spent)
    | some t => (.bound,book.set h (.ready t))
  | _, _ => (.rejected,book)

def release (book : Book) (h : Nat) (key m : Bytes) (z : Option Bytes) : Event × Book :=
  (match z with
   | none => .rejected
   | some s => .released h key m s, book.set h .spent)

def early (tail : Nat) (id : String) (second : Bool) (fields : List Bytes) :
    OracleComp (Source tail) Nat :=
  (fun b => num b % n) <$>
    prefixAt tail (Security.query id 66 (earlyLabel second) fields) ⟨66,by omega⟩

def generate (tail : Nat) (id : String) (d : Nat) (seed : Bytes) :
    OracleComp (Source tail) (Option Reservation) := do
  if 0 < d ∧ d < n ∧ seed.size = 32 then
    let pk := pack (base d)
    let fields := [seed,be 66 d,pk]
    let a ← early tail id false fields
    let b ← early tail id true fields
    return if a ≠ 0 ∧ b ≠ 0 then some ⟨pk,a,b⟩ else none
  else return none

def step (tail : Nat) (sp : Profile) (d : Nat) (book : Book) :
    Move → OracleComp (Source tail) (Event × Book)
  | .publish => do
    let u ← liftComp ($ᵗ Seed : ProbComp Seed) (Source tail)
    publish book <$> generate tail sp.id d (be 32 u.val)
  | .bind h ctx i bound => pure (bindPair sp book h ctx i bound)
  | .sign h m pairs =>
    match book[h]? with
    | some (.ready t) =>
      release book h t.group.pk m <$> simulateQ (view sp.id tail) (finish sp d t m pairs)
    | _ => pure (.rejected,book)

structure Output where
  ctx : Context
  message : Bytes
  nonce : PackedPoint
  response : Scalar

structure Opponent (tail : Nat) (σ : Type) where
  initial : σ
  act : Log → σ → OracleComp (Source tail) (Move × σ)
  output : Log → σ → OracleComp (Source tail) Output

def sessions (sp : Profile) (d : Nat) (a : Opponent tail σ) :
    Nat → Log → σ → Book → OracleComp (Source tail) (Log × σ)
  | 0, log, mem, _ => pure (log,mem)
  | count+1, log, mem, book => do
    let (cmd,next) ← a.act log mem
    let (answer,book') ← step tail sp d book cmd
    sessions sp d a count ((cmd,answer) :: log) next book'

/-- Freshness is by final aggregate and message across all rosters and
    tweak lists. Only a successful partial signature counts. -/
def eligible (sp : Profile) (pk : Bytes) (log : Log) (out : Output) : Option PackedPoint := by
  classical
  exact do
    guard (pk ∈ out.ctx.keys)
    let g ← build sp out.ctx
    guard (¬ ∃ cmd h z, (cmd,Event.released h g.pk out.message z) ∈ log)
    SchnorrAdapter.decode g.pk

def checkOutput (tail : Nat) (sp : Profile) (pk : Bytes) (log : Log) (out : Output) :
    OracleComp (Source tail) Bool :=
  match eligible sp pk log out with
  | none => pure false
  | some k => do
    let e ← ask sp.id tail (out.message,k,out.nonce)
    return rSigma.verify (lift (some k)) (some out.nonce) e out.response

def trial (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ) (count : Nat) :
    OracleComp (Source tail) Bool := do
  let (log,mem) ← sessions sp d.val.val a count [] a.initial []
  let out ← a.output log mem
  checkOutput tail sp (pack (base d.val.val)) log out

theorem generate_fixed (id : String) (stream : Bytes → Raw tail) (d : Nat) (seed : Bytes) :
    simulateQ (streamHandler stream) (generate tail id d seed) =
      pure (reserve (streamProfile id stream) d seed) := by
  by_cases valid : 0 < d ∧ d < n ∧ seed.size = 32
  · have eq (label : String) (fields : List Bytes) :
        hash (streamProfile id stream) label fields =
          num (SchnorrRoute.rawPrefix (stream (Security.query id 66 label fields)) 66) % n := rfl
    simp [generate,reserve,valid,guard,early,prefixAt,streamHandler,eq]
    split <;> rfl
  · simp [generate,reserve,valid,guard]

def draftStep (sp : Profile) (d : Nat) (book : Book) : Move → ProbComp (Event × Book)
  | .publish => do
    let u ← $ᵗ Seed
    return publish book (reserve sp d (be 32 u.val))
  | .bind h ctx i bound => pure (bindPair sp book h ctx i bound)
  | .sign h m pairs =>
    match book[h]? with
    | some (.ready t) =>
      pure (release book h t.group.pk m (attempt sp (some t) d m pairs).2)
    | _ => pure (.rejected,book)

theorem step_fixed (id : String) (stream : Bytes → Raw tail) (d : Nat) (book : Book)
    (cmd : Move) :
    let sp := streamProfile id stream
    simulateQ (streamHandler stream) (step tail sp d book cmd) = draftStep sp d book cmd := by
  intro sp
  cases cmd with
  | publish =>
    have coins (p : ProbComp Seed) :
        simulateQ (streamHandler stream) (liftComp p (Source tail)) = p := by
      induction p using OracleComp.inductionOn with
      | pure a => simp
      | query_bind i k ih =>
        rw [liftComp_bind,liftComp_query,simulateQ_bind]
        simp [streamHandler]
        exact bind_congr ih
    simp only [step,draftStep,simulateQ_bind,coins,simulateQ_map,show sp.id = id from rfl,
      generate_fixed,map_pure]
    rfl
  | bind => simp [step,draftStep]
  | sign h m pairs =>
    simp only [step,draftStep]
    split
    · rw [simulateQ_map,show sp.id = id from rfl,view_fixed,finish_fixed,map_pure]
      rfl
    · rw [simulateQ_pure]

def draftSessions (id : String) (stream : Bytes → Raw tail) (d : Nat) (a : Opponent tail σ) :
    Nat → Log → σ → Book → ProbComp (Log × σ)
  | 0, log, mem, _ => pure (log,mem)
  | count+1, log, mem, book => do
    let (cmd,next) ← simulateQ (streamHandler stream) (a.act log mem)
    let (answer,book') ← draftStep (streamProfile id stream) d book cmd
    draftSessions id stream d a count ((cmd,answer) :: log) next book'

theorem sessions_fixed (id : String) (stream : Bytes → Raw tail) (d : Nat)
    (a : Opponent tail σ) (count : Nat) (log : Log) (mem : σ) (book : Book) :
    simulateQ (streamHandler stream)
      (sessions (streamProfile id stream) d a count log mem book) =
        draftSessions id stream d a count log mem book := by
  induction count generalizing log mem book with
  | zero => simp [sessions,draftSessions]
  | succ count ih =>
    rw [sessions,draftSessions,simulateQ_bind]
    apply bind_congr
    rintro ⟨cmd,next⟩
    rw [simulateQ_bind,step_fixed]
    apply bind_congr
    rintro ⟨answer,book'⟩
    exact ih _ _ _

local instance : DecidableEq Point := Classical.decEq _

def wins (sp : Profile) (pk : Bytes) (log : Log) (out : Output) : Bool :=
  match eligible sp pk log out with
  | none => false
  | some k => verify sp k.val out.message (out.nonce.val ++ be 66 out.response.val)

/-- For any fixed byte stream, the adaptive game answers with the
    draft's reserve, claim and attempt and checks a packed signature. -/
theorem trial_fixed (id : String) (stream : Bytes → Raw tail) (d : Forgery.Key)
    (a : Opponent tail σ) (count : Nat) :
    let sp := streamProfile id stream
    simulateQ (streamHandler stream) (trial sp d a count) = (do
      let (log,mem) ← draftSessions id stream d.val.val a count [] a.initial []
      let out ← simulateQ (streamHandler stream) (a.output log mem)
      return wins sp (pack (base d.val.val)) log out) := by
  intro sp
  rw [trial,simulateQ_bind,sessions_fixed]
  apply bind_congr
  rintro ⟨log,mem⟩
  rw [simulateQ_bind]
  apply bind_congr
  intro out
  unfold checkOutput wins
  split
  · rw [simulateQ_pure]
  · rename_i k hk
    rw [simulateQ_bind,← signing_read sp tail out.message k out.nonce,show sp.id = id from rfl,view_fixed]
    simp only [read,SchnorrAdapter.decode_ok,simulateQ_spec_query,fixed,
      QueryImpl.add_apply_inr,pure_bind,simulateQ_pure]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [verify_valid]
    exact ⟨fun h => of_decide_eq_true h,fun h => decide_eq_true h⟩

private theorem early_cost (tail : Nat) (id : String) (second : Bool) (fields : List Bytes) :
    (early tail id second fields).IsQueryBoundP (charge id tail) 0 := by
  simp [early,prefixAt,charge,SchnorrRoute.chargeRaw,onCell,early_route]

private theorem generate_cost (tail : Nat) (id : String) (d : Nat) (seed : Bytes) :
    (generate tail id d seed).IsQueryBoundP (charge id tail) 0 := by
  unfold generate
  split
  · apply isQueryBoundP_bind (m := 0) (early_cost _ _ _ _)
    intro a _
    apply isQueryBoundP_bind (m := 0) (early_cost _ _ _ _)
    simp
  · simp

private theorem step_cost (tail : Nat) (sp : Profile) (d : Nat) (book : Book) (cmd : Move) :
    (step tail sp d book cmd).IsQueryBoundP (charge sp.id tail) 1 := by
  cases cmd with
  | publish =>
    have coins (p : ProbComp Seed) :
        (liftComp p (Source tail)).IsQueryBoundP (charge sp.id tail) 0 := by
      induction p using OracleComp.inductionOn with
      | pure x => simp
      | query_bind i k ih =>
        rw [liftComp_bind,liftComp_query]
        apply isQueryBoundP_bind (m := 0) (n := 0)
        · change ((fun x => x) <$> (liftM ((Source tail).query (.inl i)) :
            OracleComp (Source tail) _)).IsQueryBoundP (charge sp.id tail) 0
          simp [charge,SchnorrRoute.chargeRaw]
        exact fun u _ => ih u
    simp only [step]
    apply isQueryBoundP_bind (m := 1) (coins _)
    intro u _
    rw [isQueryBoundP_map_iff]
    exact (generate_cost _ _ _ _).mono (by decide)
  | bind => simp [step]
  | sign h m pairs =>
    simp only [step]
    split
    · rw [isQueryBoundP_map_iff]
      simp only [finish]
      split
      · split
        · simp
        · rw [simulateQ_bind]
          apply isQueryBoundP_bind (n := 1) (m := 0)
          · unfold read
            split <;> simp [view,ask,charge,SchnorrRoute.chargeRaw]
          · simp
      · simp
    · simp

def Opponent.bounded (a : Opponent tail σ) (id : String) (q qOut : Nat) : Prop :=
  (∀ log mem, (a.act log mem).IsQueryBoundP (charge id tail) q) ∧
  (∀ log mem, (a.output log mem).IsQueryBoundP (charge id tail) qOut)

private theorem sessions_cost (sp : Profile) (d : Nat) (a : Opponent tail σ)
    (count q : Nat) (cost : ∀ log mem, (a.act log mem).IsQueryBoundP (charge sp.id tail) q)
    (log : Log) (mem : σ) (book : Book) :
    (sessions sp d a count log mem book).IsQueryBoundP (charge sp.id tail) (count*(q+1)) := by
  induction count generalizing log mem book with
  | zero => simp [sessions]
  | succ count ih =>
    rw [sessions,Nat.succ_mul,show count*(q+1)+(q+1) = q+(1+count*(q+1)) by omega]
    apply isQueryBoundP_bind (cost log mem)
    rintro ⟨cmd,next⟩ _
    apply isQueryBoundP_bind (step_cost _ _ _ _ _)
    rintro ⟨answer,book'⟩ _
    exact ih _ _ _

theorem trial_cost (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count q qOut : Nat) (cost : a.bounded sp.id q qOut) :
    (trial sp d a count).IsQueryBoundP (charge sp.id tail) (count*(q+1)+(qOut+1)) := by
  apply isQueryBoundP_bind (sessions_cost _ _ _ _ _ cost.1 _ _ _)
  rintro ⟨log,mem⟩ _
  apply isQueryBoundP_bind (cost.2 log mem)
  intro out _
  unfold checkOutput
  split <;> simp [ask,charge,SchnorrRoute.chargeRaw]

/-- Replacing reduced challenges with uniform scalars costs at most
    one draw error per challenge query, including final verification.
    This bound covers the joint distribution of the win bit and cache. -/
theorem challenge_gap (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count q qOut : Nat) (cost : a.bounded sp.id q qOut) :
    letI : MeasurableSpace (Bool × Store tail) := ⊤
    let p := trial sp d a count
    measureETVDist ((simulateQ (Bytes →ₒ Raw tail).romImpl p).run ∅)
      ((simulateQ (byteHandler sp.id tail) p).run ∅)
      ≤ ↑(count*(q+1)+(qOut+1)) * drawEpsilon :=
  SchnorrRoute.liftRaw_run tail (onCell sp.id) _ (trial_cost _ _ _ _ _ _ cost)

def releasedHandles : Log → List Nat
  | [] => []
  | (_, .released h _ _ _) :: log => h :: releasedHandles log
  | _ :: log => releasedHandles log

private def invariant (log : Log) (book : Book) : Prop :=
  (releasedHandles log).Nodup ∧ ∀ h ∈ releasedHandles log, book[h]? = some .spent

private theorem set_preserves {log : Log} {book : Book} {i : Nat}
    (inv : invariant log book) (live : book[i]? ≠ some .spent) (entry : Entry) :
    invariant log (book.set i entry) := by
  refine ⟨inv.1,fun h mem => ?_⟩
  have ne : i ≠ h := by rintro rfl; exact live (inv.2 _ mem)
  rw [List.getElem?_set_ne ne]
  exact inv.2 h mem

private theorem step_preserves {log : Log} {book next : Book} {reply : Event}
    (sp : Profile) (tail d : Nat) (cmd : Move) (inv : invariant log book)
    (mem : (reply,next) ∈ support (step tail sp d book cmd)) :
    invariant ((cmd,reply) :: log) next := by
  cases cmd with
  | publish =>
    obtain ⟨_,_,rest⟩ := mem_support_bind_peel _ _ mem
    obtain ⟨r,_,eq⟩ := mem_support_map_peel _ _ rest
    cases r with
    | none =>
      cases eq
      exact inv
    | some r =>
      cases eq
      refine ⟨inv.1,fun h member => ?_⟩
      have old := inv.2 h member
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose]
      exact old
  | bind h ctx i bound =>
    have eq := eq_of_mem_support_pure _ mem
    unfold bindPair at eq
    split at eq
    · rename_i r g pending _
      have live : book[h]? ≠ some .spent := by simp [pending]
      split at eq <;> cases eq <;> exact set_preserves inv live _
    · cases eq
      exact inv
  | sign h m pairs =>
    simp only [step] at mem
    split at mem
    · rename_i t ready
      have live : book[h]? ≠ some .spent := by simp [ready]
      have kept := set_preserves inv live .spent
      obtain ⟨z,_,eq⟩ := mem_support_map_peel _ _ mem
      cases z with
      | none =>
        cases eq
        exact kept
      | some z =>
        cases eq
        simp only [invariant,releasedHandles,List.nodup_cons,List.mem_cons]
        refine ⟨⟨fun old => live (inv.2 _ old),inv.1⟩,?_⟩
        rintro j (rfl | old)
        · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp ready).choose
        · exact kept.2 _ old
    · cases eq_of_mem_support_pure _ mem
      exact inv

/-- Every path releases at most one share per handle. This holds even
    for arbitrary interleavings, repeated claims and failed attempts.
    Distinct handles can still draw the same seed. -/
theorem one_shot (sp : Profile) (d : Nat) (a : Opponent tail σ) (count : Nat)
    (past : Log) (memory : σ)
    (mem : (past,memory) ∈ support (sessions sp d a count [] a.initial [])) :
    (releasedHandles past).Nodup := by
  suffices ∀ log state book, invariant log book →
      (past,memory) ∈ support (sessions sp d a count log state book) →
        (releasedHandles past).Nodup from
    this [] a.initial [] (by simp [invariant,releasedHandles]) mem
  clear mem
  induction count with
  | zero =>
    intro log state book inv path
    cases eq_of_mem_support_pure _ path
    exact inv.1
  | succ count ih =>
    intro log state book inv path
    obtain ⟨⟨cmd,next⟩,_,rest⟩ := mem_support_bind_peel _ _ path
    obtain ⟨⟨reply,book'⟩,transition,rest⟩ := mem_support_bind_peel _ _ rest
    exact ih _ next book' (step_preserves sp tail d cmd inv transition) rest

/-!
The ordinary fork's Candidate carries an untweaked roster proof. Here
the whole output, including its tweaks, travels alongside the checked
key until the final challenge. Only the message and two packed points
belong to the challenge address.
-/
namespace Replay

local instance : UniformAnswerMeasure (Unit →ₒ Scalar) :=
  UniformAnswerMeasure.ofFiniteNonempty _
local instance : SampleableType Scalar := SampleableType.ofFintype _

structure Submission where
  out : Output
  key : PackedPoint

def submit (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ) (count : Nat) :
    OracleComp (Source tail) (Option Submission) := do
  let (log,mem) ← sessions sp d.val.val a count [] a.initial []
  let out ← a.output log mem
  return (eligible sp (pack (base d.val.val)) log out).map (Submission.mk out)

private theorem submit_cost (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count q qOut : Nat) (cost : a.bounded sp.id q qOut) :
    (submit sp d a count).IsQueryBoundP (charge sp.id tail) (count*(q+1)+qOut) := by
  apply isQueryBoundP_bind (sessions_cost _ _ _ _ _ cost.1 _ _ _)
  rintro ⟨log,mem⟩ _
  simp only [bind_pure_comp,isQueryBoundP_map_iff]
  exact cost.2 log mem

abbrev Program := OracleComp World (Option Submission)
abbrev BytesProgram (tail : Nat) := OracleComp (Source tail) (Option Submission)

def compile (id : String) (p : BytesProgram tail) : Program :=
  Prod.fst <$> (simulateQ (adapter id tail) p).run ∅

def wrap (p : Program) : Adversary where
  main _ := do
    match ← p with
    | none => return ((#[],(none,none),⟨none,none,0,[]⟩),∅)
    | some c =>
      let t : Commitment := (some c.key,some c.out.nonce)
      let _ ← OracleSpec.query (spec := World) (.inr (c.out.message,t))
      return ((c.out.message,t,⟨some c.out.ctx.keys,some c.key,c.out.response,c.out.ctx.tweaks⟩),∅)

private def check : Option Submission → OracleComp World Bool
  | none => pure false
  | some c => do
    let e ← OracleSpec.query (spec := World) (.inr (c.out.message,some c.key,some c.out.nonce))
    return rSigma.verify (lift (some c.key)) (some c.out.nonce) e c.out.response

private def verifyBytes (id : String) (tail : Nat) :
    Option Submission → OracleComp (Source tail) Bool
  | none => pure false
  | some c => do
    let e ← ask id tail (c.out.message,c.key,c.out.nonce)
    return rSigma.verify (lift (some c.key)) (some c.out.nonce) e c.out.response

private theorem submit_check (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ) (count : Nat) :
    (submit sp d a count >>= verifyBytes sp.id tail) = trial sp d a count := by
  simp only [submit,trial,bind_assoc,pure_bind]
  apply bind_congr
  rintro ⟨log,mem⟩
  apply bind_congr
  intro out
  unfold checkOutput
  split <;> rename_i h <;> rw [h] <;> rfl

private def covered (st : Fork.SimState Bytes Commitment Scalar) : Prop :=
  ∀ t, (st.1 t).isSome → t ∈ st.2

private theorem log_covers :
    (Fork.unifForward Bytes Commitment Scalar + Fork.roImpl Bytes Commitment Scalar).PreservesInv
      covered := by
  rintro (n | t) ⟨cache,log⟩ inv z mem
  · have eq := (Fork.mem_support_unifForward_run_iff Bytes n _ z).mp mem
    exact eq.symm ▸ inv
  · change z ∈ support ((Fork.roImpl Bytes Commitment Scalar t).run (cache,log)) at mem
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
private theorem selected_iff (p : Program) (q : Nat)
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

private theorem check_managed (p : Program) :
    Prod.fst <$> (simulateQ handler (p >>= check)).run (∅,[]) =
      (fun x => x.verified) <$> main (wrap p) := by
  simp only [main,Fork.runTrace,wrap,simulateQ_bind,StateT.run_bind,map_bind,
    bind_assoc,map_pure]
  apply bind_congr
  rintro ⟨o,cache,log⟩
  cases o with
  | none =>
    simp only [check,simulateQ_pure,StateT.run_pure,map_pure,pure_bind]
    split <;> rfl
  | some c =>
    simp only [check,simulateQ_bind,StateT.run_bind,simulateQ_spec_query,handler,
      QueryImpl.add_apply_inr,simulateQ_pure,StateT.run_pure,map_bind,map_pure,
      bind_assoc,pure_bind]
    let addr := (c.out.message,(some c.key,some c.out.nonce))
    cases h : cache addr with
    | none =>
      rw [Fork.roImpl_run_none Bytes addr cache log h]
      simp [protocol,addr]
    | some e =>
      rw [Fork.roImpl_run_some Bytes addr cache log e h]
      simp [protocol,addr] at h ⊢
      rw [h]

variable {α β : Type}

open ReplayTable

private theorem final_read (id : String) (c : Option Submission)
    (s : Store tail) (t : Table) (ok : Aligned id s t) :
    Prod.fst <$> ReplayTable.play (check c) t =ᵈ
      Prod.fst <$> (simulateQ (byteHandler id tail) (verifyBytes id tail c)).run s := by
  cases c with
  | none => simp [check,verifyBytes,play_pure]
  | some c =>
    let h : Cell := (c.out.message,c.key,c.out.nonce)
    have eq := ok h
    rw [check,play_bind,verifyBytes,simulateQ_bind,StateT.run_bind,ask,simulateQ_map,
      StateT.run_map,bind_map_left,simulateQ_spec_query,byteHandler,QueryImpl.add_apply_inr]
    cases hs : s (address id h) with
    | some v =>
      rw [hs] at eq
      erw [play_hit h t _ eq,QueryImpl.withCaching_run_some _ hs]
      simp [play_pure]
    | none =>
      rw [hs] at eq
      erw [play_miss h t eq,QueryImpl.withCaching_run_none _ hs]
      simp only [map_bind,bind_map_left,play_pure,map_pure,simulateQ_pure,StateT.run_pure,
        bind_assoc,SchnorrRoute.liftRawImpl,QueryImpl.mk_apply,onCell,
        route_address,Option.isSome_some,ite_true,SchnorrAdapter.liftRaw_factored]
      apply EvalDistEq.bind_right
      intro e
      symm
      refine (OracleComp.EvalDistEq.bind_congr_of_support _
        (g := fun _ => pure (rSigma.verify (lift (some c.key)) (some c.out.nonce) e c.out.response)) ?_).trans
        (OracleComp.EvalDistEq.bind_const _ _)
      intro v hv
      rw [SchnorrAdapter.liftWithTail_support tail e v hv]

private theorem joint (id : String) (p : BytesProgram tail)
    (s : Store tail) (t : Table) (ok : Aligned id s t) :
    (ReplayTable.play ((simulateQ (adapter id tail) p).run s) t >>=
      fun z => Prod.fst <$> ReplayTable.play (check z.1.1) z.2) =ᵈ
    ((simulateQ (byteHandler id tail) p).run s >>=
      fun z => Prod.fst <$> (simulateQ (byteHandler id tail) (verifyBytes id tail z.1)).run z.2) := by
  induction p using OracleComp.inductionOn generalizing s t with
  | pure x =>
    simp only [simulateQ_pure,StateT.run_pure,play_pure,pure_bind]
    exact final_read id x s t ok
  | query_bind i k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,play_bind,bind_assoc]
    exact ReplayTable.step id i s t ok _ _ (fun v s' t' law => ih v s' t' law)

private theorem compiled_check (id : String) (p : BytesProgram tail) :
    (fun x => x.verified) <$> main (wrap (compile id p)) =ᵈ
      Prod.fst <$> (simulateQ (byteHandler id tail) (p >>= verifyBytes id tail)).run ∅ := by
  rw [← check_managed]
  refine (Fork.simulateQ_uniformImpl_evalDistEq _).symm.trans ?_
  rw [simulateQ_map]
  change Prod.fst <$> ReplayTable.play (compile id p >>= check) (∅,[]) =ᵈ _
  rw [compile,bind_map_left,play_bind,map_bind,simulateQ_bind,StateT.run_bind,map_bind]
  exact joint id p ∅ (∅,[]) (fun _ => rfl)

/-- A successful path includes a history starting at the empty book
    and empty caches. The peer's final reads continue from the same
    caches, and the last read supplies the verifier's challenge. -/
def historyOf (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count : Nat) (x : Trace) : Prop :=
  ∃ past mem out key s t next last e,
    (((past,mem),s),t) ∈ support ((simulateQ handler ((simulateQ (adapter sp.id tail)
      (sessions sp d.val.val a count [] a.initial [])).run ∅)).run (∅,[])) ∧
    ((out,next),last) ∈ support ((simulateQ handler ((simulateQ (adapter sp.id tail)
      (a.output past mem)).run s)).run t) ∧
    eligible sp (pack (base d.val.val)) past out = some key ∧
    (releasedHandles past).Nodup ∧
    x.forgery = (out.message,(some key,some out.nonce),
      ⟨some out.ctx.keys,some key,out.response,out.ctx.tweaks⟩) ∧
    (e,(x.roCache,x.queryLog)) ∈ support
      ((Fork.roImpl Bytes Commitment Scalar x.target).run last)

private theorem recover (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count : Nat) (x : Trace)
    (mem : x ∈ support (main (wrap (compile sp.id (submit sp d a count)))))
    (valid : x.verified = true) : historyOf sp d a count x := by
  unfold main Fork.runTrace at mem
  obtain ⟨z,hz,rest⟩ := mem_support_bind_peel _ _ mem
  obtain rfl := eq_of_mem_support_pure _ rest
  simp only [wrap,compile,submit,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,
    bind_map_left,bind_assoc,pure_bind] at hz
  obtain ⟨⟨⟨⟨past,memory⟩,s⟩,t⟩,hp,rest⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨⟨⟨out,next⟩,last⟩,ho,rest⟩ := mem_support_bind_peel _ _ rest
  cases parsed : eligible sp (pack (base d.val.val)) past out with
  | none =>
    simp only [parsed,Option.map_none,simulateQ_pure,StateT.run_pure] at rest
    obtain rfl := eq_of_mem_support_pure _ rest
    simp only at valid
    split at valid <;> contradiction
  | some k =>
    simp only [parsed,Option.map_some,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,
      simulateQ_spec_query,QueryImpl.add_apply_inr] at rest
    obtain ⟨⟨e,final⟩,he,done⟩ := mem_support_bind_peel _ _ rest
    obtain rfl := eq_of_mem_support_pure _ done
    have path := mem_support_of_mem_support_simulateQ_run _ _ _ hp
    have once := one_shot sp d.val.val a count past memory
      (mem_support_of_mem_support_simulateQ_run _ _ _ path)
    exact ⟨past,memory,out,k,s,t,next,last,e,hp,ho,parsed,once,rfl,he⟩

/-- Both paths recover checked, fresh outputs, possibly with different
    rosters or tweak lists. Extraction gives the scalar of their common
    final aggregate, while the experiment still knows Alice's secret. -/
theorem aggregate_bound (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count q qOut : Nat) (cost : a.bounded sp.id q qOut) :
    let queries := count*(q+1)+qOut
    let adv := wrap (compile sp.id (submit sp d a count))
    let ε := Pr{let z ← (simulateQ (Bytes →ₒ Raw tail).romImpl (trial sp d a count)).run ∅}[z.1 = true] - ↑(queries+1) * drawEpsilon
    ε * (ε / (queries + 1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let result ← replay adv queries}[success result ∧
        ∃ x y, result = some (x,y) ∧ historyOf sp d a count x ∧ historyOf sp d a count y] := by
  intro queries adv ε
  let : MeasurableSpace (Bool × Store tail) := ⊤
  have compiled := compiled_check sp.id (submit sp d a count)
  rw [submit_check] at compiled
  have eq := compiled.prEvent_eq (· = true)
  simp only [prEvent_map] at eq
  have le : ε ≤ Pr{let x ← main adv}[x.verified = true] := by
    apply tsub_le_iff_right.mpr
    have gap := challenge_gap sp d a count q qOut cost
    rw [← Nat.add_assoc] at gap
    exact (prEvent_le_prEvent_add_measureETVDist _
      ((simulateQ (byteHandler sp.id tail) (trial sp d a count)).run ∅)
      (fun z => z.1 = true) Measurable.of_discrete).trans (add_le_add eq.symm.le gap)
  have budget : nmaHashQueryBound Bytes (compile sp.id (submit sp d a count)) queries := by
    rw [compile,nmaHashQueryBound,isQueryBoundP_map_iff]
    exact adapter_cost sp.id _ queries (submit_cost sp d a count q qOut cost) ∅
  have sel : Pr{let x ← main adv}[x.verified = true] =
      Pr{let x ← main adv}[(select queries x).isSome] :=
    prEvent_congr_of_support _ _ _ fun _ mem => (selected_iff _ queries budget mem).symm
  rw [sel] at le
  refine (mul_le_mul' le (tsub_le_tsub_right (ENNReal.div_le_div_right le _) _)).trans
    ((replay_bound adv queries).trans (prEvent_mono_of_support _ _ _ ?_))
  intro result mem ok
  refine ⟨ok,?_⟩
  obtain ⟨x,y,_,_,rfl,_⟩ := ok
  obtain ⟨path,i,_,second,_,hx,_,_,hy,rfl,rfl⟩ :=
    contextFork_success (main adv) (nmaForkBudget queries) (.inr ()) (select queries) mem
  have good (path : PFunctor.FreeM.Path (main adv))
      (sel : select queries (PFunctor.FreeM.output _ path) = some i) :
      historyOf sp d a count (PFunctor.FreeM.output _ path) := by
    apply recover _ _ _ _ _ _ (Fork.verified_of_forkPoint_eq_some Bytes sel)
    have reach := mem_support_replayFirstPath (main adv) path
    have image := Set.mem_image_of_mem (PFunctor.FreeM.output (main adv)) reach
    rw [← support_map,map_output_replayFirstPath] at image
    exact image
  exact ⟨_,_,rfl,good path hx,good second.path hy⟩

end Replay

end
end P521.Spec.Security.MuSig.Live.RawChallenge.Reservations
