import MuSigOracle
import MuSigPrior

/-!
An adaptive, nonce-only ROM experiment for honest MuSig2 signing. The
opponent picks the roster, signer position and optional message at Begin,
and presents arbitrary messages and nonce rosters to Finish. It sees the
handle and public pair, or the result of attempting to sign. It can also
query the same nonce oracle. The key and seed tape are private.

Other protocol domains (e.g. session binding and Schnorr challenge) use
the same fixed profile in both games. This compares nonce handling, not
whether the adversary can forge a signature or compute a hidden scalar.
-/

namespace P521.Spec.Security.MuSig

open OracleComp OracleSpec

/-- Use the original cache, not the cache after the first write, for
    both lookups. Distinct framing is what makes this valid. -/
def replacement (sp : Profile) (s : Session) (c : Cache) :
    ProbComp (Option Secrets × Cache) := do
  let qa := s.request sp.id .first
  let qb := s.request sp.id .second
  let x ← (match c qa with | some a => pure a | none => $ᵗ Draw)
  let y ← (match c qb with | some b => pure b | none => $ᵗ Draw)
  let c₁ := if (c qa).isSome then c else c.cacheQuery qa x
  let c₂ := if (c qb).isSome then c₁ else c₁.cacheQuery qb y
  return (sampled s x y, c₂)

theorem run_eq_replacement (sp : Profile) (s : Session) (c : Cache) (hs : s.valid) :
    run sp s c = replacement sp s c := by
  have ab := slots_ne s sp.id
  have usingDraw (c' : Cache) (x y : Draw)
      (ha : c' (s.request sp.id .first) = some x)
      (hb : c' (s.request sp.id .second) = some y) :
      start (cached sp c') s.group s.index s.secret s.message s.fresh = sampled s x y := by
    apply start_eq_sampled _ hs
    · simp [cached, ha]
    · simp [cached, hb]
  unfold run replacement
  dsimp only
  cases ha : c (s.request sp.id .first) with
  | none =>
    rw [randomOracle.run_eq, ha]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
    apply bind_congr
    intro x
    rw [randomOracle.run_eq, QueryCache.cacheQuery_of_ne _ _ ab.symm]
    cases hb : c (s.request sp.id .second) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      apply bind_congr
      intro y
      rw [usingDraw _ x y (by rw [QueryCache.cacheQuery_of_ne _ _ ab, QueryCache.cacheQuery_self])
        (QueryCache.cacheQuery_self _ _ _)]
    | some y =>
      simp only [Option.isSome_some, ↓reduceIte, pure_bind]
      rw [usingDraw _ x y (QueryCache.cacheQuery_self _ _ _)
        ((QueryCache.cacheQuery_of_ne _ _ ab.symm).trans hb)]
  | some x =>
    rw [randomOracle.run_eq, ha]
    simp only [Option.isSome_some, ↓reduceIte, pure_bind]
    rw [randomOracle.run_eq]
    cases hb : c (s.request sp.id .second) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      apply bind_congr
      intro y
      rw [usingDraw _ x y ((QueryCache.cacheQuery_of_ne _ _ ab).trans ha)
        (QueryCache.cacheQuery_self _ _ _)]
    | some y =>
      simp only [Option.isSome_some, ↓reduceIte, pure_bind]
      rw [usingDraw _ x y ha hb]

/-- Expose raw guesses only in the nonce domain. This cannot accidentally
    alias one of the other domains fixed by the experiment. -/
inductive Command where
  | begin (roster : Roster) (position : Nat) (message : Option Bytes)
  | finish (handle : Nat) (message : Bytes) (pairs : List Bytes)
  | probe (mode : Option Bytes) (slot : Slot) (fields : List Bytes)

inductive Reply where
  | began (handle : Nat) (pair : Bytes)
  | finished (share : Bytes)
  | answer (bytes : Bytes)
  | rejected

structure State where
  cache : Cache
  seeds : List Seed
  handles : List (Option Secrets)
  deriving Inhabited

def State.consume (st : State) (h : Nat) : State :=
  {st with handles := st.handles.set h none}

abbrev NonceAlgorithm := Profile → Session → Cache → ProbComp (Option Secrets × Cache)

private instance validDecidable (s : Session) : Decidable s.valid := by
  unfold Session.valid
  infer_instance

def step (nonce : NonceAlgorithm) (sp : Profile) (secret : Nat)
    (cmd : Command) (st : State) : ProbComp (Reply × State) :=
  match cmd with
  | .begin g i m =>
    match st.seeds with
    | [] => pure (.rejected, st)
    | seed :: more => do
      let s : Session := ⟨g, i, secret, m, be 32 seed.val⟩
      let st := {st with seeds := more}
      if s.valid then
        let (result, cache) ← nonce sp s st.cache
        match result with
        | none => return (.rejected, {st with cache})
        | some sec =>
          return (.began st.handles.length sec.pair,
            {st with cache, handles := st.handles ++ [some sec]})
      else
        return (.rejected, st)
  | .finish h m pairs =>
    let result := (attempt sp (st.handles[h]?.join) secret m pairs).2
    let reply := match result with | some share => Reply.finished share | none => .rejected
    pure (reply, st.consume h)
  | .probe mode slot fields => do
    let (x, cache) ← (nonceSpec.randomOracle (query sp.id 66 (label mode slot) fields)).run st.cache
    return (.answer (be 66 x.val), {st with cache})

/-- A strategy sees only public replies (newest first). Any private
    random tape of the adversary may be fixed when interpreting strategy. -/
abbrev Strategy := List Reply → Command

def play (nonce : NonceAlgorithm) (sp : Profile) (secret : Nat)
    (strategy : Strategy) : Nat → List Reply → State → ProbComp (List Reply × State)
  | 0, history, st => pure (history, st)
  | n+1, history, st => do
    let (reply, st') ← step nonce sp secret (strategy history) st
    play nonce sp secret strategy n (reply :: history) st'

theorem step_eq_replacement (sp : Profile) (secret : Nat) (cmd : Command) (st : State) :
    step run sp secret cmd st = step replacement sp secret cmd st := by
  cases cmd with
  | begin g i m =>
    unfold step
    cases st.seeds with
    | nil => rfl
    | cons seed more =>
      dsimp only
      split
      · rename_i valid
        rw [run_eq_replacement _ _ _ valid]
      · rfl
  | finish | probe => rfl

/-- Full adaptive transcript and state equality, for every finite
    horizon, strategy, cache and seed tape, even with repeated seeds. -/
theorem play_eq_replacement (sp : Profile) (secret : Nat) (adversary : Strategy)
    (n : Nat) (history : List Reply) (st : State) :
    play run sp secret adversary n history st =
      play replacement sp secret adversary n history st := by
  induction n generalizing history st with
  | zero => rfl
  | succ n ih =>
    unfold play
    rw [step_eq_replacement]
    apply bind_congr
    rintro ⟨reply, st'⟩
    exact ih _ _

/-- A handle that has been spent is distinguishable from one that
    has not yet been allocated; Begin only appends handles. -/
def State.spent (st : State) (h : Nat) : Prop :=
  st.handles[h]? = some none

theorem consume_spent (st : State) (h : Nat) (bound : h < st.handles.length) :
    (st.consume h).spent h := List.getElem?_set_self bound

theorem finish_rejected_spent (nonce : NonceAlgorithm) (sp : Profile) (secret : Nat)
    (st : State) (h : Nat) (m : Bytes) (pairs : List Bytes) (gone : st.spent h) :
    step nonce sp secret (.finish h m pairs) st = pure (.rejected, st.consume h) := by
  have absent : st.handles[h]?.join = none := by rw [gone]; rfl
  simp [step, absent, attempt]

theorem finish_rejected_message (nonce : NonceAlgorithm) (sp : Profile) (secret : Nat)
    (st : State) (h : Nat) (m fixed : Bytes) (pairs : List Bytes) (sec : Secrets)
    (live : st.handles[h]? = some (some sec))
    (bound : sec.message = some fixed) (wrong : fixed ≠ m) :
    step nonce sp secret (.finish h m pairs) st = pure (.rejected, st.consume h) := by
  simp only [step]
  rw [live]
  change pure (match (attempt sp (some sec) secret m pairs).2 with
    | some share => Reply.finished share | none => .rejected, st.consume h) = _
  rw [wrong_message _ _ _ _ _ _ bound wrong]

theorem finish_rejected_pair (nonce : NonceAlgorithm) (sp : Profile) (secret : Nat)
    (st : State) (h : Nat) (m : Bytes) (pairs : List Bytes) (sec : Secrets)
    (live : st.handles[h]? = some (some sec))
    (wrong : pairs[sec.position]? ≠ some sec.pair) :
    step nonce sp secret (.finish h m pairs) st = pure (.rejected, st.consume h) := by
  simp only [step]
  rw [live]
  simp [attempt, share, wrong, guard]

theorem step_preserves_spent (nonce : NonceAlgorithm) (sp : Profile) (secret : Nat)
    (cmd : Command) (st : State) (h : Nat) (gone : st.spent h) (r : Reply × State)
    (reach : r ∈ support (step nonce sp secret cmd st)) : r.2.spent h := by
  cases cmd with
  | begin g i m =>
    simp only [step] at reach
    cases hs : st.seeds with
    | nil =>
      simp only [hs] at reach
      have e := eq_of_mem_support_pure _ reach
      rwa [e]
    | cons seed more =>
      simp only [hs] at reach
      split at reach
      · obtain ⟨⟨sec, cache⟩, _, mem⟩ := mem_support_bind_peel _ _ reach
        cases sec with
        | none =>
          have e := eq_of_mem_support_pure _ mem
          rwa [e]
        | some sec =>
          have e := eq_of_mem_support_pure _ mem
          rw [e]
          have hi : h < st.handles.length :=
            List.getElem?_eq_some_iff.mp gone |>.choose
          unfold State.spent
          rw [List.getElem?_append_left hi]
          exact gone
      · have e := eq_of_mem_support_pure _ reach
        rwa [e]
  | probe mode slot fields =>
    obtain ⟨⟨x, cache⟩, _, mem⟩ := mem_support_bind_peel _ _ reach
    have e := eq_of_mem_support_pure _ mem
    rwa [e]
  | finish handle m pairs =>
    have e := eq_of_mem_support_pure _ reach
    rw [e]
    unfold State.spent State.consume
    by_cases same : handle = h
    · subst handle
      have hi : h < st.handles.length :=
        List.getElem?_eq_some_iff.mp gone |>.choose
      exact List.getElem?_set_self hi
    · rwa [List.getElem?_set_ne same]

theorem play_preserves_spent (nonce : NonceAlgorithm) (sp : Profile) (secret : Nat)
    (strategy : Strategy) (steps : Nat) (history : List Reply) (st : State) (h : Nat)
    (gone : st.spent h) (r : List Reply × State)
    (reach : r ∈ support (play nonce sp secret strategy steps history st)) : r.2.spent h := by
  induction steps generalizing history st with
  | zero =>
    have e := eq_of_mem_support_pure _ reach
    rwa [e]
  | succ steps ih =>
    obtain ⟨⟨reply, st'⟩, reached, mem⟩ := mem_support_bind_peel _ _ reach
    exact ih _ _ (step_preserves_spent _ _ _ _ _ _ gone _ reached) mem

end P521.Spec.Security.MuSig
