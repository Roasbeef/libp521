import HDWidth
import MuSigSupport
import MuSigReplayTrace

/-!
The Go trace uses the SHAKE256 profile. Realize its local replies as
possible outcomes of the nonce game. The seed is the one in the trace.
The oracle can choose the exact 66-byte answer on a miss and must keep
an earlier answer on a hit.
-/
namespace P521.Spec.Security.MuSig

open Triple OracleComp

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

theorem shake_full : FullWidth shake := fun q => shake_size q 66

/-- A caller can resume with prior handles and an agreeing cache. The
    history and state are initial conditions for this suffix. -/
theorem shake_replay (d : Nat) (a : Strategy) (us : List Seed) (history : List Reply)
    (st : State) (same : Agrees shake st.cache) :
    replayPublic shake d a us history st ∈
      support (transcript run shake d a us.length history st) := by
  have h := replay_support shake shake_full ∅ (clean_empty shake) d a us history st st.cache
  rw [cached_empty] at h
  exact h same

-- Finish ignores the extra seed drawn at each command in the public
-- game. The first seed and the handle index are identical in both runs.
private theorem pair_history (d : Nat) (a : Strategy) (history : List Reply) (st : State)
    (g : Roster) (i : Nat) (bound : Option Bytes) (m pair : Bytes) (pairs : List Bytes)
    (u : Seed) (result : Reply)
    (beginCmd : a history = .begin g i bound)
    (finishCmd : a (.began st.handles.length pair :: history) =
      .finish st.handles.length m pairs)
    (pairOK : replayPair shake d st u g i bound m pairs =
      (.began st.handles.length pair,result,{st with handles := st.handles ++ [none]})) :
    replayPlay shake d a 2 history {st with seeds := u :: st.seeds} =
      (result :: .began st.handles.length pair :: history,
        {st with handles := st.handles ++ [none]}) ∧
    replayPublic shake d a [u,0] history st =
      result :: .began st.handles.length pair :: history := by
  unfold replayPair at pairOK
  simp only [replayStep] at pairOK
  cases hs : start shake g i d bound (be 32 u.val) with
  | none => simp [hs] at pairOK
  | some t =>
    simp only [hs,Prod.mk.injEq,Reply.began.injEq] at pairOK
    obtain ⟨⟨_,rfl⟩,rfl,endState⟩ := pairOK
    simp only [replayPlay,replayPublic,beginCmd,replayStep,hs,finishCmd,endState,and_self]

/-- The public history records the most recent reply first. The
    fixed-tape experiment also returns the actual spent slot and
    preserves every earlier handle and every unused seed. -/
theorem pair_support (d : Nat) (a : Strategy) (history : List Reply) (st : State)
    (same : Agrees shake st.cache) (g : Roster) (i : Nat) (bound : Option Bytes)
    (m pair : Bytes) (pairs : List Bytes) (u : Seed) (result : Reply)
    (beginCmd : a history = .begin g i bound)
    (finishCmd : a (.began st.handles.length pair :: history) =
      .finish st.handles.length m pairs)
    (pairOK : replayPair shake d st u g i bound m pairs =
      (.began st.handles.length pair,result,{st with handles := st.handles ++ [none]})) :
    let replies := result :: .began st.handles.length pair :: history
    replies ∈ support (transcript run shake d a 2 history st) ∧
    ∃ t, Agrees shake t ∧
      (replies,{st with cache := t, handles := st.handles ++ [none]}) ∈
        support (play run shake d a 2 history {st with seeds := u :: st.seeds}) := by
  obtain ⟨fixed,publicEq⟩ := pair_history _ _ _ _ _ _ _ _ _ _ _ _ beginCmd finishCmd pairOK
  have publicRun := shake_replay d a [u,0] history st same
  rw [publicEq] at publicRun
  have tapeRun := play_support shake shake_full ∅ (clean_empty shake) d a 2 history
    {st with seeds := u :: st.seeds} st.cache
  rw [cached_empty] at tapeRun
  specialize tapeRun same
  rw [fixed] at tapeRun
  exact ⟨publicRun,tapeRun⟩

/-- The pair and local response from a successful session are jointly
    reachable. The game does not ask the other signers for shares. -/
theorem session_support (a : Strategy) (history : List Reply) (st : State)
    (same : Agrees shake st.cache) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (m pair z : Bytes) (pairs shares : List Bytes) (sig : Bytes)
    (trace : sessionTrace shake g i sk fresh bound m pair z pairs shares sig)
    (beginCmd : a history = .begin g i bound)
    (finishCmd : a (.began st.handles.length pair :: history) =
      .finish st.handles.length m pairs) :
    let replies := Reply.finished z :: .began st.handles.length pair :: history
    replies ∈ support (transcript run shake (num sk) a 2 history st) ∧
    ∃ (u : Seed) (t : Cache), be 32 u.val = fresh ∧ Agrees shake t ∧
      (replies,{st with cache := t, handles := st.handles ++ [none]}) ∈
        support (play run shake (num sk) a 2 history {st with seeds := u :: st.seeds}) := by
  obtain ⟨u,seed,ok,_⟩ := session_replay _ _ _ _ _ _ _ _ _ _ _ _ st trace
  obtain ⟨publicRun,t,agree,runOK⟩ :=
    pair_support _ _ _ _ same _ _ _ _ _ _ _ _ beginCmd finishCmd ok
  exact ⟨publicRun,u,t,seed,agree,runOK⟩

/-- A matched signer can reject during NonceGen. The exact seed has
    been read, but no handle has been allocated. -/
theorem start_rejection_support (a : Strategy) (history : List Reply) (st : State)
    (same : Agrees shake st.cache) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (k₁ k₂ : Nat)
    (trace : startTrace shake g i sk fresh bound k₁ k₂ none)
    (beginCmd : a history = .begin g i bound) :
    ∃ (u : Seed) (t : Cache), be 32 u.val = fresh ∧ Agrees shake t ∧
      (.rejected,{st with cache := t}) ∈
        support (step run shake (num sk) (a history) {st with seeds := u :: st.seeds}) := by
  obtain ⟨u,seed,ok⟩ := rejected_start _ _ _ _ _ _ _ _ st trace
  have h := step_support shake shake_full ∅ (clean_empty shake) (num sk) (a history)
    {st with seeds := u :: st.seeds} st.cache
  rw [cached_empty,beginCmd] at h
  specialize h same
  rw [ok] at h
  obtain ⟨t,ht,mem⟩ := h
  rw [beginCmd]
  exact ⟨u,t,seed,ht,mem⟩

/-- After a successful start, a failed message, pair or preparation
    check gives a reachable rejection with the allocated slot spent. -/
theorem finish_rejection_support (a : Strategy) (history : List Reply) (st : State)
    (same : Agrees shake st.cache) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (k₁ k₂ : Nat) (m pair : Bytes) (pairs : List Bytes)
    (made : roster shake g.keys = some g)
    (trace : startTrace shake g i sk fresh bound k₁ k₂ (some pair))
    (beginCmd : a history = .begin g i bound)
    (finishCmd : a (.began st.handles.length pair :: history) =
      .finish st.handles.length m pairs)
    (bad : ¬((bound = none ∨ bound = some m) ∧ pairs[i]? = some pair ∧
      (prepare shake g m pairs).isSome)) :
    let replies := Reply.rejected :: .began st.handles.length pair :: history
    replies ∈ support (transcript run shake (num sk) a 2 history st) ∧
    ∃ (u : Seed) (t : Cache), be 32 u.val = fresh ∧ Agrees shake t ∧
      (replies,{st with cache := t, handles := st.handles ++ [none]}) ∈
        support (play run shake (num sk) a 2 history {st with seeds := u :: st.seeds}) := by
  obtain ⟨u,seed,iff⟩ := rejected_finish_iff _ _ _ _ _ _ _ _ _ m pairs st made trace
  obtain ⟨publicRun,t,agree,runOK⟩ :=
    pair_support _ _ _ _ same _ _ _ _ _ _ _ _ beginCmd finishCmd (iff.mpr bad)
  exact ⟨publicRun,u,t,seed,agree,runOK⟩

end P521.Spec.Security.MuSig
