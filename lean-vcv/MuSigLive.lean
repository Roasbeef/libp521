import MuSigFork
import SchnorrTypedAdapter

/-!
Share the final challenge table with a live MuSig2 signer. The
opponent sees only the public transcript. It can make challenge
queries before deciding on its next command or its final output.

Specializing the table to the draft profile will recover the old
experiment. The signer here still knows the secret scalar.
-/
namespace P521.Spec.Security.MuSig.Live

open OracleComp OracleSpec SchnorrCurve FiatShamir AggregateFork
open scoped ENNReal
open SchnorrCurve.Short256 (E)
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

abbrev History := List (Command × Reply)

def slots : History → Handles
  | [] => []
  | (cmd,r) :: past => updateHandles (slots past) cmd r

/-- A successful share records the message at Finish, even when
    Begin announced a nonce without a message. -/
def released (log : History) (g : Roster) (m : Bytes) : Prop :=
  ∃ later past z h pairs t, log = later ++ (.finish h m pairs,.finished z) :: past ∧
    (slots past)[h]? = some (some t) ∧ t.group = g

open scoped Classical in
/-- Parse and check the roster and freshness before querying the
    final challenge. Reject malformed encodings instead of reducing
    out-of-range scalars or interpreting invalid points as zero. -/
def parse (sp : Profile) (pk : Bytes) (scope : Scope) (log : History) (out : Target) :
    Option (Candidate sp pk) :=
  if member : pk ∈ out.keys then
    match made : roster sp out.keys with
    | none => none
    | some g =>
      if ∀ t, released log t out.message → ¬scope.same g t then
        match code : SchnorrAdapter.decode g.pk, SchnorrAdapter.unpack out.signature with
        | some k, some (some r,s) =>
          some ⟨out.keys,out.message,k,r,s,member,g,made,SchnorrAdapter.decode_bytes code⟩
        | _, _ => none
      else none
  else none

structure Player (sp : Profile) where
  act : History → OracleComp World Command
  output : History → OracleComp World Target
  built : ∀ log g i m, Command.begin g i m ∈ support (act log) → roster sp g.keys = some g

def Player.bounded {sp : Profile} (a : Player sp) (q qOut : Nat) : Prop :=
  (∀ log, nmaHashQueryBound Bytes (a.act log) q) ∧
  (∀ log, nmaHashQueryBound Bytes (a.output log) qOut)

/-- Use the same typed address as the verifier. The fallback retains
    the old behavior on a round whose coordinates fail to decode. -/
def read (sp : Profile) (pk m rx : Bytes) : OracleComp World E :=
  match SchnorrAdapter.decode pk, SchnorrAdapter.decode rx with
  | some key, some r => OracleSpec.query (spec := World) (.inr (m,some key,some r))
  | _, _ => pure ⟨shortChallenge sp [rx,pk,m], Nat.mod_lt _ (by decide)⟩

/-- Only the final challenge changes. The draft still computes the
    aggregate commitments, binding coefficient and packed nonce. -/
def finish (sp : Profile) (d : Nat) (t : Secrets) (m : Bytes) (pairs : List Bytes) :
    OracleComp World (Option Bytes) := do
  let i := t.position
  let g := t.group
  if (t.message = none ∨ t.message = some m) ∧ pairs[i]? = some t.pair ∧
      (0 < d ∧ d < n ∧ g.keys[i]? = some (pack (base d))) then
    match prepare sp g m pairs with
    | none => return none
    | some r =>
      let e ← read sp g.pk m (pack r.nonce)
      let k := (t.first + r.binding*t.second)%n
      return (do
        let a ← g.weights[i]?
        let z := be 66 (response k e.val (a*d))
        let _ ← checkShare g {r with challenge := e.val} i z
        return z : Option Bytes)
  else return none

/-- Clear the slot on every Finish, including rejection. Begin and
    Probe use the nonce experiment's existing cache and seed tape. -/
def execute (nonce : NonceAlgorithm) (sp : Profile) (d : Nat) (cmd : Command)
    (st : State) : OracleComp World (Reply × State) :=
  match cmd with
  | .finish h m pairs => do
    let z ← match st.handles[h]?.join with
      | none => pure none
      | some t => finish sp d t m pairs
    return (match z with | none => .rejected | some s => .finished s,st.consume h)
  | _ => liftComp (step nonce sp d cmd st) World

def interact (nonce : NonceAlgorithm) (sp : Profile) (d : Nat) (a : Player sp) :
    Nat → History → State → OracleComp World History
  | 0, log, _ => pure log
  | steps+1, log, st => do
    let cmd ← a.act log
    let u ← liftComp ($ᵗ Seed : ProbComp Seed) World
    let (r,next) ← execute nonce sp d cmd {st with seeds := [u]}
    interact nonce sp d a steps ((cmd,r) :: log) next

def program (nonce : NonceAlgorithm) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Player sp) (steps : Nat) : Program sp (pack (base d.val.val)) := do
  let log ← interact nonce sp d.val.val a steps [] ⟨∅,[],[]⟩
  let out ← a.output log
  return parse sp (pack (base d.val.val)) scope log out

private theorem read_cost (sp : Profile) (pk m rx : Bytes) :
    nmaHashQueryBound Bytes (read sp pk m rx) 1 := by
  unfold read
  split <;> simp [nmaHashQueryBound]

theorem execute_cost (nonce : NonceAlgorithm) (sp : Profile) (d : Nat) (cmd : Command)
    (st : State) : nmaHashQueryBound Bytes (execute nonce sp d cmd st) 1 := by
  cases cmd with
  | begin | probe =>
    exact nmaHashQueryBound_mono Bytes (nmaHashQueryBound_liftComp_zero Bytes _) (by decide)
  | finish h m pairs =>
    simp only [execute]
    split
    · simp [nmaHashQueryBound]
    apply nmaHashQueryBound_bind Bytes (Q₁ := 1) (Q₂ := 0)
    · simp only [finish]
      split
      · split
        · simp [nmaHashQueryBound]
        · exact nmaHashQueryBound_bind Bytes (Q₂ := 0) (read_cost _ _ _ _)
            (by intros; simp [nmaHashQueryBound])
      · simp [nmaHashQueryBound]
    · intros; simp [nmaHashQueryBound]

theorem interact_cost (nonce : NonceAlgorithm) (sp : Profile) (d : Nat) (a : Player sp)
    (steps q : Nat) (budget : ∀ log, nmaHashQueryBound Bytes (a.act log) q)
    (log : History) (st : State) :
    nmaHashQueryBound Bytes (interact nonce sp d a steps log st) (steps*(q+1)) := by
  induction steps generalizing log st with
  | zero => simp [interact,nmaHashQueryBound]
  | succ steps ih =>
    rw [interact, Nat.succ_mul, show steps*(q+1)+(q+1) = q+(0+(1+steps*(q+1))) by omega]
    apply nmaHashQueryBound_bind Bytes (budget log)
    intro cmd
    apply nmaHashQueryBound_bind Bytes (nmaHashQueryBound_liftComp_zero Bytes _)
    intro u
    apply nmaHashQueryBound_bind Bytes (execute_cost _ _ _ _ _)
    rintro ⟨r,next⟩
    exact ih _ _

theorem program_cost (nonce : NonceAlgorithm) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Player sp) (steps q qOut : Nat) (budget : a.bounded q qOut) :
    nmaHashQueryBound Bytes (program nonce sp d scope a steps) (steps*(q+1)+qOut) := by
  apply nmaHashQueryBound_bind Bytes (interact_cost _ _ _ _ _ _ budget.1 _ _)
  intro log
  exact nmaHashQueryBound_bind Bytes (Q₂ := 0) (budget.2 log) (by intros; simp [nmaHashQueryBound])

variable {sp : Profile} {pk : Bytes} {scope : Scope} {log : History} {out : Target}

/-- A candidate can pass the parser exactly when its roster is
    fresh for this message. Verification still has to check s. -/
def unused (scope : Scope) (log : History) (c : Candidate sp pk) :=
  ∀ g t, roster sp c.keys = some g → released log t c.message → ¬scope.same g t

theorem parse_exact {c : Candidate sp pk} (parsed : parse sp pk scope log out = some c) :
    c.target = out ∧ unused scope log c := by
  unfold parse at parsed
  split at parsed
  · split at parsed
    · contradiction
    · rename_i g made
      split at parsed
      · rename_i fresh
        split at parsed
        · rename_i k r s code sig
          obtain rfl := Option.some.inj parsed
          have bytes := Option.some.inj (SchnorrAdapter.unpack_exact _ _ sig).1
          constructor
          · change Target.mk out.keys out.message (r.val ++ be 66 s.val) = _
            change r.val ++ be 66 s.val = out.signature at bytes
            rw [bytes]
          · intro u t hu
            obtain rfl := Option.some.inj (made.symm.trans hu)
            exact fresh t
        · contradiction
      · contradiction
  · contradiction

theorem parse_candidate (c : Candidate sp pk) (fresh : unused scope log c) :
    parse sp pk scope log c.target = some c := by
  obtain ⟨g,made,key⟩ := c.built
  have free : ∀ t, released log t c.message → ¬scope.same g t := fun t => fresh g t made
  have code : SchnorrAdapter.decode g.pk = some c.key := by
    rw [← key,SchnorrAdapter.decode_ok]
  unfold Candidate.target
  simp only [parse,c.member,↓reduceDIte,SchnorrAdapter.unpack_pack]
  split
  · grind
  · rename_i u found
    obtain rfl := Option.some.inj (found.symm.trans made)
    split
    case isFalse h => exact (h free).elim
    split
    · rename_i k r s hk hs
      obtain rfl := Option.some.inj (hk.symm.trans code)
      obtain ⟨eq,eqs⟩ := Prod.mk.inj (Option.some.inj hs)
      cases Option.some.inj eq
      cases eqs
      rfl
    · grind

abbrev handler := Fork.unifForward Bytes Commitment E + Fork.roImpl Bytes Commitment E

/-- Require one continuous execution of the managed oracle, starting
    with an empty table and ending at this trace's cache and query log.
    Bare support of a program would allow inconsistent repeated reads. -/
def recorded (nonce : NonceAlgorithm) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Player sp) (steps : Nat) (x : Trace) : Prop :=
  ∃ past, ∃ c : Candidate sp (pack (base d.val.val)), ∃ st next e,
    (past,st) ∈ support ((simulateQ handler (interact nonce sp d.val.val a steps []
      ⟨∅,[],[]⟩)).run (∅,[])) ∧
    (c.target,next) ∈ support ((simulateQ handler (a.output past)).run st) ∧
    unused scope past c ∧
    x.forgery = (c.message,(some c.key,some c.nonce),⟨some c.keys,some c.key,c.s,[]⟩) ∧
    (e,(x.roCache,x.queryLog)) ∈ support
      ((Fork.roImpl Bytes Commitment E x.target).run next)

private theorem recorded_of_verified (nonce : NonceAlgorithm) (sp : Profile) (d : Forgery.Key)
    (scope : Scope) (a : Player sp) (steps : Nat) (x : Trace)
    (mem : x ∈ support (main (wrap (program nonce sp d scope a steps))))
    (valid : x.verified = true) : recorded nonce sp d scope a steps x := by
  unfold main Fork.runTrace at mem
  obtain ⟨z,hz,rest⟩ := mem_support_bind_peel _ _ mem
  obtain rfl := eq_of_mem_support_pure _ rest
  simp only [wrap,program,simulateQ_bind,StateT.run_bind,
    bind_assoc,pure_bind] at hz
  obtain ⟨⟨past,st⟩,hp,rest⟩ := mem_support_bind_peel _ _ hz
  obtain ⟨⟨out,next⟩,ho,rest⟩ := mem_support_bind_peel _ _ rest
  cases parsed : parse sp (pack (base d.val.val)) scope past out with
  | none =>
    simp only [parsed,simulateQ_pure,StateT.run_pure] at rest
    obtain rfl := eq_of_mem_support_pure _ rest
    simp only at valid
    split at valid <;> contradiction
  | some c =>
    simp only [parsed,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure,
      simulateQ_spec_query,QueryImpl.add_apply_inr] at rest
    obtain ⟨⟨e,final⟩,he,last⟩ := mem_support_bind_peel _ _ rest
    obtain rfl := eq_of_mem_support_pure _ last
    obtain ⟨bytes,free⟩ := parse_exact parsed
    exact ⟨past,c,st,next,e,hp,bytes.symm ▸ ho,free,rfl,he⟩

local instance : UniformAnswerMeasure (Unit →ₒ E) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- The signer still runs with the real key. This yields an
    aggregate scalar, not a solver for the designated signer's key. -/
theorem live_bound (nonce : NonceAlgorithm) (sp : Profile) (d : Forgery.Key) (scope : Scope)
    (a : Player sp) (steps q qOut : Nat) (budget : a.bounded q qOut) :
    let p := program nonce sp d scope a steps
    let queries := steps*(q+1)+qOut
    let ε := Pr{let x ← main (wrap p)}[x.verified = true]
    ε * (ε / (queries + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤
      Pr{let result ← replay (wrap p) queries}[success result ∧
        ∃ x y, result = some (x,y) ∧ recorded nonce sp d scope a steps x ∧
          recorded nonce sp d scope a steps y] := by
  intro p queries ε
  refine (candidate_bound p queries (program_cost _ _ _ _ _ _ _ _ budget)).trans
    (prEvent_mono_of_support _ _ _ ?_)
  rintro _ mem ⟨ok,x,y,rfl,_⟩
  obtain ⟨path,i,loc,second,_,hx,_,_,hy,rfl,rfl⟩ :=
    contextFork_success (main (wrap p)) (nmaForkBudget queries) (.inr ()) (select queries) mem
  have good (path : PFunctor.FreeM.Path (main (wrap p)))
      (sel : select queries (PFunctor.FreeM.output _ path) = some i) :
      recorded nonce sp d scope a steps (PFunctor.FreeM.output _ path) := by
    apply recorded_of_verified _ _ _ _ _ _ _ _ (Fork.verified_of_forkPoint_eq_some Bytes sel)
    have reach := mem_support_replayFirstPath (main (wrap p)) path
    have image := Set.mem_image_of_mem (PFunctor.FreeM.output (main (wrap p))) reach
    rwa [← support_map,map_output_replayFirstPath] at image
  exact ⟨ok,_,_,rfl,good path hx,good second.path hy⟩

end
end P521.Spec.Security.MuSig.Live
