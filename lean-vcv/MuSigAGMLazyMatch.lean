import MuSigAGMLazyTape
import MuSigAGMLazyReplay

/-!
Compare the supplied tape with the real reservation path on the stream
completed after the nonce prefetch. The only probes that matter are those
of the reference player, including its final submission.
-/

namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp SchnorrCurve OMDL.Binding Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw)
noncomputable section
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000

variable {q r tail : Nat}

def reference (id : String) (d : Forgery.Key) (u : NonceTape.Draws q)
    (b : Probes.Player q r) (stream : Bytes → Raw tail) : NonceTape.Reference q :=
  ⟨d,u,streamProfile id stream,Probes.strategy b (streamProfile id stream)⟩

private def pastLog (id : String) (d : Forgery.Key) (u : NonceTape.Draws q)
    (b : Probes.Player q r) (stream : Bytes → Raw tail) : Log :=
  let sp := streamProfile id stream
  Single.playLog sp d.val (NonceTape.suppliedTape u)
    ((Probes.strategy b sp).move (pack (base d.val.val))) q le_rfl [] []

/-- Only the probe addresses enter the seed hit event. -/
def observed (id : String) (d : Forgery.Key) (u : NonceTape.Draws q)
    (b : Probes.Player q r) (stream : Bytes → Raw tail) : Reads :=
  (Probes.queries b (streamProfile id stream) (pack (base d.val.val))
    (pastLog id d u b stream)).map fun x => (x,0)

theorem observed_length (id : String) (d : Forgery.Key) (u : NonceTape.Draws q)
    (b : Probes.Player q r) (stream : Bytes → Raw tail) :
    (observed id d u b stream).length ≤ (q+1)*r := by
  rw [observed,List.length_map]
  have h := Probes.count b (streamProfile id stream) (pack (base d.val.val))
    (pastLog id d u b stream)
  rw [pastLog,Shared.length_play,List.length_nil,Nat.add_zero] at h
  exact h

/-- The real player follows the reference path whenever the reference
    probes avoid the private addresses. Repeated seeds are allowed. -/
theorem match_tape (id : String) (d : Forgery.Key) (seeds : Fin q → Seed)
    (b : Probes.Player q r) (stream : Bytes → Raw tail)
    {v : NonceTape.Draws q × Cache tail}
    (hit : v ∈ support ((simulateQ (Bytes →ₒ Raw tail).randomOracle
      (prefetchTape tail id d seeds)).run ∅))
    (clean : ¬ NonceTape.Hits id d (observed id d v.1 b stream) seeds) :
    NonceTape.Matched (reference id d v.1 b stream)
      ⟨streamProfile id (complete v.2 stream),seeds,
        Probes.strategy b (streamProfile id (complete v.2 stream))⟩ := by
  let sp := streamProfile id stream
  let tp := streamProfile id (complete v.2 stream)
  let pk := pack (base d.val.val)
  have reply : NonceTape.Replies tp d seeds v.1 :=
    prefetch_replies id d seeds _ ((replay _ _ hit).2 _ (complete_agrees _ stream))
  have untouched (x : Bytes) (width : Nat)
      (away : ∀ i c, x ≠ NonceTape.address id d (seeds i) c) :
      tp.expand x width = sp.expand x width := by
    simp only [tp,sp,streamProfile,complete,prefetch_only id d seeds hit x away,Option.getD_none]
  have pub : NonceTape.PublicReads tp sp :=
    NonceTape.public_of_private d seeds rfl untouched
  have forward : NonceTape.PublicReads sp tp :=
    ⟨fun xs => (pub.digest xs).symm,fun xs => (pub.weight xs).symm,
      fun xs => (pub.binding xs).symm,fun xs => (pub.challenge xs).symm⟩
  have agree : NonceTape.SamePeer pk (Probes.strategy b tp) (Probes.strategy b sp)
      (pastLog id d v.1 b stream) := by
    apply Probes.stable
    intro x mem width
    refine (untouched x width ?_).symm
    intro i c eq
    exact clean ⟨i,c,List.mem_map.mpr ⟨(x,0),List.mem_map.mpr ⟨x,mem,rfl⟩,eq⟩⟩
  have same := forward.play_eq d (NonceTape.suppliedTape v.1)
    ((Probes.strategy b sp).move pk) ((Probes.strategy b tp).move pk)
    q le_rfl [] [] (fun _ _ h => (agree.1 _ _ h).symm)
  refine ⟨reply,pub,?_⟩
  change NonceTape.SamePeer pk (Probes.strategy b tp) (Probes.strategy b sp)
    (NonceTape.play tp d seeds ((Probes.strategy b tp).move pk) q le_rfl [] [])
  rw [NonceTape.play_eq,reply.tape_eq,← same]
  exact agree

end
end P521.Spec.Security.MuSig.AGM.Lazy
