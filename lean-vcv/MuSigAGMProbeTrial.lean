import MuSigAGMProbes
import MuSigAGMSeedSessions

/-!
Run a bounded probe tree through the reservation API. The opponent
stores the reads made while choosing the last move. It learns the
event for that move only on the next call, including at submission.
-/
namespace P521.Spec.Security.MuSig.AGM.Probes

open OracleComp FirstUse Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw rawPrefix)
noncomputable section

set_option exponentiation.threshold 2048

variable {tail q r : Nat} {α : Type}

def Tree.live (tail : Nat) : {r : Nat} → Tree α r → OracleComp (Source tail) (α × List Step)
  | _, .done out => pure (out,[])
  | _, .ask addr width next => do
    let raw ← (Source tail).query (.inr addr)
    let reply := rawPrefix raw width
    (fun rest => (rest.1,Step.read addr reply :: rest.2)) <$> (next reply).live tail

theorem Tree.live_fixed (id : String) (stream : Bytes → Raw tail) (tree : Tree α r) :
    simulateQ (streamHandler stream) (tree.live tail) =
      pure (tree.run (streamProfile id stream)) := by
  induction tree with
  | done => simp [live,run]
  | ask addr width next ih =>
    rw [live,simulateQ_bind,simulateQ_spec_query]
    rw [show streamHandler stream (.inr addr) = pure (stream addr) from rfl]
    simp only [pure_bind,simulateQ_map,ih,map_pure]
    rfl

theorem Tree.live_cost (id : String) (tail : Nat) (tree : Tree α r) :
    (tree.live tail).IsQueryBoundP (charge id tail) r := by
  induction tree with
  | done => simp [live]
  | ask addr width next ih =>
    rw [live,isQueryBoundP_query_bind_iff]
    refine ⟨Or.inr (Nat.succ_pos _),fun raw => ?_⟩
    rw [isQueryBoundP_map_iff]
    exact (ih (rawPrefix raw width)).mono (by split <;> omega)

private def resume (log : Log) (mem : List Step) : List Step :=
  match log with
  | [] => mem
  | e :: _ => mem ++ [.move e.1 e.2]

def opponent (tail : Nat) (pk : Bytes) (a : Player q r) : Opponent tail (List Step) where
  initial := []
  act log mem :=
    let past := resume log mem
    (fun result => (result.1,past ++ result.2)) <$> (a.move pk log past).live tail
  output log mem :=
    (fun result => result.1.out) <$> (a.submit pk log (resume log mem)).live tail

theorem opponent_bounded (id : String) (tail : Nat) (pk : Bytes) (a : Player q r) :
    (opponent tail pk a).bounded id r r := by
  constructor <;> intro log mem <;> simp only [opponent,isQueryBoundP_map_iff] <;>
    exact Tree.live_cost _ _ _

private theorem replay (id : String) (stream : Bytes → Raw tail) (d : Forgery.Key)
    (pk : Bytes) (a : Player q r) (k : Nat) (log : Log) (mem : List Step) (book : Book)
    (ok : resume log mem = history a (streamProfile id stream) pk log) :
    let sp := streamProfile id stream
    let peer := strategy a sp
    let b := opponent tail pk a
    (do
      let (l,m) ← draftSessions id stream d.val.val b k log mem book
      let out ← simulateQ (streamHandler stream) (b.output l m)
      return wins sp pk l out) =
      (fun l => wins sp pk l (peer.submit pk l).out) <$>
        NonceTape.sessions sp d (peer.move pk) k log book := by
  induction k generalizing log mem book with
  | zero =>
    simp only [draftSessions,NonceTape.sessions,pure_bind,opponent,simulateQ_map,
      Tree.live_fixed id,map_pure,ok,strategy]
  | succ k ih =>
    simp only [draftSessions,NonceTape.sessions,bind_assoc,map_bind]
    have act :
        simulateQ (streamHandler stream) ((opponent tail pk a).act log mem) =
          let sp := streamProfile id stream
          let past := history a sp pk log
          pure ((strategy a sp).move pk log,past ++ ((a.move pk log past).run sp).2) := by
      simp only [opponent,simulateQ_map,Tree.live_fixed id,map_pure,ok,strategy]
    rw [act,pure_bind]
    apply bind_congr
    rintro ⟨ans,bk⟩
    exact ih _ _ _ (by rw [resume,history])

/-- Evaluate the actual reservation trial under one fixed raw stream.
    The only remaining randomness is in the draft publication steps. -/
theorem trial_fixed (id : String) (stream : Bytes → Raw tail) (d : Forgery.Key)
    (a : Player q r) (k : Nat) :
    let sp := streamProfile id stream
    let pk := pack (base d.val.val)
    let peer := strategy a sp
    simulateQ (streamHandler stream) (trial sp d (opponent tail pk a) k) =
      (fun log => wins sp pk log (peer.submit pk log).out) <$>
        NonceTape.sessions sp d (peer.move pk) k [] [] := by
  intro sp pk peer
  rw [Live.RawChallenge.Reservations.trial_fixed]
  exact replay id stream d pk a k [] [] [] rfl

/-- Sample the tape independently of the fixed stream. This compares
    the verification bit alone. Representation checks are separate. -/
theorem trial_seed (id : String) (stream : Bytes → Raw tail) (d : Forgery.Key)
    (a : Player q r) :
    let sp := streamProfile id stream
    let pk := pack (base d.val.val)
    let peer := strategy a sp
    simulateQ (streamHandler stream) (trial sp d (opponent tail pk a) q) =ᵈ
      (fun seeds =>
        let log := NonceTape.play sp d seeds (peer.move pk) q le_rfl [] []
        wins sp pk log (peer.submit pk log).out) <$> NonceTape.seedDraw q := by
  intro sp pk peer
  rw [trial_fixed]
  simpa only [Functor.map_map,Function.comp_def] using
    (NonceTape.sessions_eq sp d (peer.move pk) q [] []).symm.map
      (fun log => wins sp pk log (peer.submit pk log).out)

end
end P521.Spec.Security.MuSig.AGM.Probes
