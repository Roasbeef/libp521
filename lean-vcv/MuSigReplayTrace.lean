import MuSigReplay
import SessionExact
import Envelope

/-!
The replay interpreter uses the same private start and finish operations
as the shared session trace. The Go signer index selects a roster slot.
The game handle instead selects the next entry in the signer's state.
-/
namespace P521.Spec.Security.MuSig

open Triple

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

private theorem seed_bytes (fresh : Bytes) (width : fresh.size = 32) :
    ∃ u : Seed, be 32 u.val = fresh := by
  refine ⟨⟨num fresh,by rw [← width]; exact num_bound fresh⟩,?_⟩
  change be 32 (num fresh) = fresh
  rw [← width,be_num]

/-- A failed start consumes the seed without allocating a handle. -/
theorem rejected_start (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (a c : Nat) (st : State)
    (trace : startTrace sp g i sk fresh bound a c none) :
    ∃ u : Seed, be 32 u.val = fresh ∧
      replayStep sp (num sk) (.begin g i bound) {st with seeds := u :: st.seeds} =
        (.rejected,st) := by
  obtain ⟨u,hu⟩ := seed_bytes fresh trace.2.1
  refine ⟨u,hu,?_⟩
  rw [replayStep]
  simp only [hu,start_exact _ _ _ _ _ _ _ _ _ trace,Option.map_none]

def replayPair (sp : Profile) (d : Nat) (st : State) (u : Seed) (g : Roster) (i : Nat)
    (bound : Option Bytes) (m : Bytes) (pairs : List Bytes) : Reply × Reply × State :=
  let (first,ready) := replayStep sp d (.begin g i bound) {st with seeds := u :: st.seeds}
  (first,replayStep sp d (.finish st.handles.length m pairs) ready)

private theorem replay_started (sp : Profile) (d : Nat) (st : State) (u : Seed)
    (g : Roster) (i : Nat) (bound : Option Bytes) (m : Bytes) (pairs : List Bytes)
    (t : Secrets) (ok : start sp g i d bound (be 32 u.val) = some t) :
    replayPair sp d st u g i bound m pairs =
      (.began st.handles.length t.pair,
        (match (attempt sp (some t) d m pairs).2 with
         | none => .rejected
         | some z => .finished z),
        {st with handles := st.handles ++ [none]}) := by
  simp only [replayPair,replayStep,ok,State.consume,List.set_append_right _ _ (le_refl _),
    List.getElem?_append_right (le_refl _),Nat.sub_self]
  rfl

/-- All failing finishes leave the same spent slot, even if a wrong
    message or a malformed roster prevented a share calculation. -/
theorem rejected_finish_iff (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (a c : Nat) (pair m : Bytes) (pairs : List Bytes) (st : State)
    (made : roster sp g.keys = some g) (trace : startTrace sp g i sk fresh bound a c (some pair)) :
    ∃ u : Seed, be 32 u.val = fresh ∧
      (replayPair sp (num sk) st u g i bound m pairs =
        (.began st.handles.length pair,.rejected,{st with handles := st.handles ++ [none]}) ↔
       ¬((bound = none ∨ bound = some m) ∧ pairs[i]? = some pair ∧
          (prepare sp g m pairs).isSome)) := by
  obtain ⟨u,hu⟩ := seed_bytes fresh trace.2.1
  let t : Secrets := ⟨a,c,pair,bound,g,i⟩
  have ok : start sp g i (num sk) bound (be 32 u.val) = some t := by
    rw [hu]
    exact start_exact _ _ _ _ _ _ _ _ _ trace
  refine ⟨u,hu,?_⟩
  rw [replay_started _ _ _ _ _ _ _ _ _ _ ok]
  change _ ↔ ¬((bound = none ∨ bound = some m) ∧ pairs[i]? = some t.pair ∧
    (prepare sp g m pairs).isSome)
  rw [← attempt_success _ _ _ _ _ _ _ _ _ _ made ok]
  cases (attempt sp (some t) (num sk) m pairs).2 <;> simp [t]

/-- The pair and share observed by the local signer are exactly those
    stored at its slot in a successfully verified session. -/
theorem session_replay (sp : Profile) (g : Roster) (i : Nat) (sk fresh : Bytes)
    (bound : Option Bytes) (m pair z : Bytes) (pairs shares : List Bytes)
    (sig : Bytes) (st : State)
    (trace : sessionTrace sp g i sk fresh bound m pair z pairs shares sig) :
    ∃ u : Seed, be 32 u.val = fresh ∧
      replayPair sp (num sk) st u g i bound m pairs =
        (.began st.handles.length pair,.finished z,{st with handles := st.handles ++ [none]}) ∧
      pairs[i]? = some pair ∧ shares[i]? = some z ∧
      combine sp g m pairs shares = some sig ∧ verify sp g.pk m sig = true := by
  obtain ⟨_,⟨t,startOk,same,done⟩,rest⟩ := session_exact _ _ _ _ _ _ _ _ _ _ _ _ trace
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,init,_⟩ := trace
  obtain ⟨u,hu⟩ := seed_bytes fresh init.2.1
  refine ⟨u,hu,?_,rest⟩
  rw [← hu] at startOk
  rw [replay_started _ _ _ _ _ _ _ _ _ _ startOk,same,done]

end P521.Spec.Security.MuSig
