import MuSigLive

/-!
Run the live signer with the draft's challenge function. For a plan
that reads only replies, erasing the commands recovers the original
experiment, including its handling of failed Finish calls.
-/
namespace P521.Spec.Security.MuSig.Live

open OracleComp OracleSpec SchnorrCurve FiatShamir AggregateFork
open SchnorrCurve.Short256 (E embed)
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- Both coordinates are present on the signing and verification
    paths. The other addresses are unused by a reply-only plan. -/
def fixed (sp : Profile) : QueryImpl World ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp +
    (⟨fun t => pure (match t.2 with
      | (some k,some r) => ⟨shortChallenge sp [r.val,k.val,t.1], Nat.mod_lt _ (by decide)⟩
      | _ => 0)⟩ : QueryImpl (Bytes × Commitment →ₒ E) ProbComp)

private theorem coins_fixed (sp : Profile) {α : Type} (p : ProbComp α) :
    simulateQ (fixed sp) (liftComp p World) = p := by
  rw [fixed,QueryImpl.simulateQ_add_liftComp_left,simulateQ_ofLift_eq_self]

private theorem read_fixed (sp : Profile) (pk m rx : Bytes) :
    simulateQ (fixed sp) (read sp pk m rx) = pure ⟨shortChallenge sp [rx,pk,m], Nat.mod_lt _ (by decide)⟩ := by
  unfold read
  split
  · rename_i k r hk hr
    rw [simulateQ_spec_query,fixed,QueryImpl.add_apply_inr]
    change pure (⟨shortChallenge sp [r.val,k.val,m], Nat.mod_lt _ (by decide)⟩ : E) = _
    rw [SchnorrAdapter.decode_bytes hk,SchnorrAdapter.decode_bytes hr]
  · rw [simulateQ_pure]

private theorem prepare_challenge {sp : Profile} {g : Roster} {m : Bytes}
    {pairs : List Bytes} {r : Round} (made : prepare sp g m pairs = some r) :
    r.challenge = shortChallenge sp [pack r.nonce,g.pk,m] := by
  unfold prepare at made
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
  rw [← Option.some.inj made]

theorem finish_fixed (sp : Profile) (d : Nat) (t : Secrets) (m : Bytes) (pairs : List Bytes) :
    simulateQ (fixed sp) (finish sp d t m pairs) = pure (share sp t d m pairs) := by
  by_cases msg : t.message = none ∨ t.message = some m
  · by_cases pair : pairs[t.position]? = some t.pair
    · by_cases key : 0 < d ∧ d < n ∧ t.group.keys[t.position]? = some (pack (base d))
      · simp only [finish,share,msg,pair,key,and_self,ite_true,guard,Option.bind_eq_bind]
        cases h : prepare sp t.group m pairs with
        | none => simp [simulateQ_pure]
        | some r =>
          rw [simulateQ_bind,read_fixed,pure_bind]
          simp only [← prepare_challenge h]
          rfl
      · simp [finish,share,msg,pair,key,guard]
    · simp [finish,share,msg,pair,guard]
  · simp [finish,share,msg,guard]

theorem execute_fixed (nonce : NonceAlgorithm) (sp : Profile) (d : Nat) (cmd : Command)
    (st : State) : simulateQ (fixed sp) (execute nonce sp d cmd st) = step nonce sp d cmd st := by
  cases cmd with
  | begin | probe => exact coins_fixed sp _
  | finish h m pairs =>
    cases ht : st.handles[h]?.join <;>
      simp [execute,step,attempt,ht,finish_fixed]
    rename_i t
    cases share sp t d m pairs <;> rfl


/-- Restore the public commands from the replies in newest-first order.
    Each command depends on the older replies only. -/
def annotate (a : Strategy) : List Reply → History
  | [] => []
  | r :: past => (a past,r) :: annotate a past

theorem replies (a : Strategy) (past : List Reply) :
    (annotate a past).map Prod.snd = past := by
  induction past <;> simp_all [annotate]

private theorem slots_annotate (a : Strategy) (past : List Reply) :
    slots (annotate a past) = handles a past := by
  induction past <;> simp_all [annotate,slots,handles]

private theorem annotate_append (a : Strategy) (later past : List Reply) :
    ∃ pre, annotate a (later ++ past) = pre ++ annotate a past ∧ pre.length = later.length := by
  induction later with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons r later ih =>
    obtain ⟨pre,eq,len⟩ := ih
    exact ⟨(a (later ++ past),r)::pre,by simp [annotate,eq],by simp [len]⟩

theorem released_iff (a : Strategy) (history : List Reply) (g : Roster) (m : Bytes) :
    released (annotate a history) g m ↔ Released a history g m := by
  constructor
  · rintro ⟨pre,past,z,h,pairs,t,eq,live,group⟩
    have hist := congrArg (List.map Prod.snd) eq
    simp only [replies,List.map_append,List.map_cons] at hist
    obtain ⟨pre',eq',len⟩ := annotate_append a (pre.map Prod.snd) (.finished z :: past.map Prod.snd)
    rw [← hist,eq] at eq'
    have tail := congrArg (List.drop pre.length) eq'
    rw [List.length_map] at len
    rw [List.drop_left,← len,List.drop_left,annotate] at tail
    obtain ⟨eqCmd,eqPast⟩ := List.cons.inj tail
    rw [eqPast,slots_annotate] at live
    exact ⟨_,_,z,h,pairs,t,hist,(congrArg Prod.fst eqCmd).symm,live,group⟩
  · rintro ⟨later,past,z,h,pairs,t,rfl,cmd,live,group⟩
    obtain ⟨pre,eq,_⟩ := annotate_append a later (.finished z :: past)
    rw [annotate,cmd] at eq
    exact ⟨pre,_,z,h,pairs,t,eq,by rwa [slots_annotate],group⟩

variable {sp : Profile}

def plain (plan : Plan sp) : Player sp where
  act log := pure (plan.act (log.map Prod.snd))
  output log := pure (plan.output (log.map Prod.snd))
  built _ _ _ _ mem := plan.built _ _ _ _ (eq_of_mem_support_pure _ mem).symm

theorem interact_fixed (nonce : NonceAlgorithm) (d : Nat) (plan : Plan sp)
    (steps : Nat) (past : List Reply) (st : State) :
    simulateQ (fixed sp) (interact nonce sp d (plain plan) steps (annotate plan.act past) st) =
      annotate plan.act <$> transcript nonce sp d plan.act steps past st := by
  induction steps generalizing past st with
  | zero => simp [interact,transcript]
  | succ steps ih =>
    rw [interact,transcript,simulateQ_bind]
    simp only [plain,replies,simulateQ_pure,pure_bind,simulateQ_bind,coins_fixed,
      execute_fixed,map_bind]
    apply bind_congr
    intro u
    apply bind_congr
    rintro ⟨r,next⟩
    exact ih (r :: past) next

/-- The final read goes to the same oracle as Finish. Parsing and
    freshness failures terminate without an extra query. -/
def check {pk : Bytes} : Option (Candidate sp pk) → OracleComp World Bool
  | none => pure false
  | some c => do
    let e ← OracleSpec.query (spec := World) (.inr (c.message,some c.key,some c.nonce))
    return rSigma.verify (lift (some c.key)) (some c.nonce) (embed e) c.s

local instance : DecidableEq Point := Classical.decEq _

open scoped Classical in
theorem check_fixed (scope : Scope) (pk : Bytes) (a : Strategy)
    (history : List Reply) (out : Target) :
    simulateQ (fixed sp) (check (parse sp pk scope (annotate a history) out)) =
      pure (decide (out.Wins scope sp pk a history)) := by
  cases parsed : parse sp pk scope (annotate a history) out with
  | none =>
    have lose : ¬ out.Wins scope sp pk a history := by
      intro win
      obtain ⟨c,rfl,_⟩ := candidate_of_win win
      have fresh := ((c.wins_iff scope a history).mp win).2
      rw [parse_candidate c (fun g t made rel =>
        fresh g t made ((released_iff a history t _).mp rel))] at parsed
      contradiction
    simp [check,lose]
  | some c =>
    obtain ⟨rfl,free⟩ := parse_exact parsed
    rw [check,simulateQ_bind,simulateQ_spec_query,fixed,QueryImpl.add_apply_inr]
    simp only [pure_bind,simulateQ_pure]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,c.wins_iff]
    have fresh := fun g t made rel => free g t made ((released_iff a history t _).mpr rel)
    rw [and_iff_left fresh]
    exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- For each key and each plan this is equality of computations.
    It holds for either freshness rule and either nonce oracle. -/
theorem trial_fixed (nonce : NonceAlgorithm) (scope : Scope) (steps : Nat)
    (d : Forgery.Key) (plan : Plan sp) :
    simulateQ (fixed sp) (program nonce sp d scope (plain plan) steps >>= check) =
      Forgery.trial sp nonce scope steps (d,plan) := by
  have start := interact_fixed nonce d.val.val plan steps [] ⟨∅,[],[]⟩
  rw [annotate] at start
  rw [program,simulateQ_bind,simulateQ_bind,start,bind_map_left,bind_assoc,
    Forgery.trial,map_eq_bind_pure_comp]
  apply bind_congr
  intro history
  simp only [plain,replies,simulateQ_pure,pure_bind,Function.comp_apply]
  exact check_fixed _ _ _ _ _


/-- Running the same verification program with the managed challenge
    oracle yields exactly the Boolean that the replay fork checks. -/
theorem check_managed {pk : Bytes} (p : Program sp pk) :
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
    let addr := (c.message,(some c.key,some c.nonce))
    cases h : cache addr with
    | none =>
      rw [Fork.roImpl_run_none Bytes addr cache log h]
      simp [protocol,addr]
    | some e =>
      rw [Fork.roImpl_run_some Bytes addr cache log e h]
      simp [protocol,addr] at h ⊢
      rw [h]

end
end P521.Spec.Security.MuSig.Live
