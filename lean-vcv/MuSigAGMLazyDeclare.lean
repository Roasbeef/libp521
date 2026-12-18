import MuSigAGMLazyMatch

/-!
At first use the declaration rule sees earlier peer replies, completed
moves and prior verifier reads. It excludes signer-internal reads.
Transferring a declaration therefore requires agreement on those replies
as well as on the peer's last submission and the verifier's decision.
-/

namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp SchnorrCurve FirstUse Live.RawChallenge Live.RawChallenge.Reservations
open SchnorrRoute (Raw)
noncomputable section
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {q r tail : Nat}

/-- Evaluate first-use declarations on the supplied tape. -/
def earlyWin (declare : FirstUse.Declare q) (b : Probes.Player q r) (d : Forgery.Key)
    (uv : Bridge.Tape q) (sp : Profile) : Prop :=
  let pk := pack (base d.val.val)
  let player := Probes.strategy b sp
  let log := Single.playLog sp d.val uv (player.move pk) q le_rfl [] []
  let sub := player.submit pk log
  ∃ agg, eligible sp pk log sub.out = some agg ∧ wins sp pk log sub.out = true ∧
    FirstUse.Covered sp pk (d.val • generator) (OMDL.publish ∘ uv) log sub declare
      (Probes.transcript b sp pk log ++ Shared.verifierReads sp sub.out agg)

theorem earlyWin.win {declare : FirstUse.Declare q} {b : Probes.Player q r} {d : Forgery.Key}
    {uv : Bridge.Tape q} {sp : Profile} (h : earlyWin declare b d uv sp) :
    Single.Win sp d uv (Probes.strategy b sp) := by
  obtain ⟨_,_,won,covered⟩ := h
  exact ⟨won,covered.represents⟩

/-- A verifier records raw answers, so equality of the reduced weights
    and challenges alone would not suffice. -/
private theorem verifier_eq {tp sp : Profile} (d : Forgery.Key) (seeds : Fin q → Seed)
    (same : tp.id = sp.id) (pub : NonceTape.PublicReads tp sp)
    (away : ∀ x w, (∀ i c, x ≠ NonceTape.address sp.id d (seeds i) c) →
      tp.expand x w = sp.expand x w) (out : Output) (agg : PackedPoint) :
    Shared.verifierReads tp out agg = Shared.verifierReads sp out agg := by
  have raw (w : Nat) (fits : w < 2^64) (label : String) (short : (text label).size < 2^64)
      (diff : ∀ c, label ≠ earlyLabel c) (xs : List Bytes) :
      tp.expand (query sp.id w label xs) w = sp.expand (query sp.id w label xs) w := by
    apply away
    intro i c eq
    exact diff c (domain_inj short (by cases c <;> decide) fits (by decide) eq).1
  have digest (keys : List Bytes) : Triple.keyDigest tp keys = Triple.keyDigest sp keys :=
    pub.digest _
  have list (keys : List Bytes) : tp.expand (Shared.digestAddress sp.id keys) 64 =
      sp.expand (Shared.digestAddress sp.id keys) 64 := by
    have h := digest keys
    rw [Triple.keyDigest,Triple.keyDigest,derive_eq,derive_eq,same] at h
    exact h
  have weight := raw 66 (by decide) "musig/weight" (by decide) (by intro c; cases c <;> decide)
  have challenge := raw 32 (by decide) "schnorr/challenge" (by decide) (by intro c; cases c <;> decide)
  simp only [Shared.verifierReads,weightAddress,address,same,digest,list,weight,challenge]

theorem early_match (id : String) (d : Forgery.Key) (seeds : Fin q → Seed)
    (b : Probes.Player q r) (stream : Bytes → Raw tail)
    {v : NonceTape.Draws q × Cache tail}
    (hit : v ∈ support ((simulateQ (Bytes →ₒ Raw tail).randomOracle
      (prefetchTape tail id d seeds)).run ∅))
    (clean : ¬ NonceTape.Hits id d (observed id d v.1 b stream) seeds)
    (declare : FirstUse.Declare q)
    (win : Transfer.accepted b ⟨d,id,complete v.2 stream,seeds⟩)
    (dec : Transfer.declared b ⟨d,id,complete v.2 stream,seeds⟩ declare) :
    earlyWin declare b d (NonceTape.suppliedTape v.1) (streamProfile id stream) := by
  let tp := streamProfile id (complete v.2 stream)
  let sp := streamProfile id stream
  let pk := pack (base d.val.val)
  let uv := NonceTape.suppliedTape v.1
  let log := Single.playLog sp d.val uv ((Probes.strategy b sp).move pk) q le_rfl [] []
  have start : earlyWin declare b d (NonceTape.tape tp d seeds) tp := by
    obtain ⟨agg,valid,covered⟩ := dec
    exact ⟨agg,valid,win,covered⟩
  obtain ⟨reply,pub,peer⟩ := match_tape id d seeds b stream hit clean
  change NonceTape.Replies tp d seeds v.1 at reply
  change NonceTape.PublicReads tp sp at pub
  change NonceTape.SamePeer pk (Probes.strategy b tp) (Probes.strategy b sp)
    (NonceTape.play tp d seeds ((Probes.strategy b tp).move pk) q le_rfl [] []) at peer
  rw [NonceTape.play_eq,reply.tape_eq] at peer
  have logs : Single.playLog tp d.val uv ((Probes.strategy b tp).move pk) q le_rfl [] [] =
      log := pub.play_eq d uv _ _ _ _ _ _ peer.1
  rw [reply.tape_eq] at start
  change earlyWin declare b d uv tp at start
  unfold earlyWin at start
  dsimp only at start
  rw [logs] at start
  rw [logs] at peer
  rw [peer.2] at start
  obtain ⟨agg,valid,won,covered⟩ := start
  have away (x : Bytes) (w : Nat) (off : ∀ i c, x ≠ NonceTape.address sp.id d (seeds i) c) :
      tp.expand x w = sp.expand x w := by
    simp only [tp,sp,streamProfile,complete,prefetch_only id d seeds hit x off,Option.getD_none]
  have trace : Probes.transcript b tp pk log = Probes.transcript b sp pk log := by
    apply Probes.transcript_stable
    intro x mem w
    refine (away x w ?_).symm
    intro i c eq
    exact clean ⟨i,c,List.mem_map.mpr ⟨(x,0),List.mem_map.mpr ⟨x,mem,rfl⟩,eq⟩⟩
  have same : tp.id = sp.id := rfl
  rw [trace,verifier_eq d seeds same pub away] at covered
  rw [pub.wins_eq] at won
  unfold eligible at valid
  rw [pub.build_eq] at valid
  refine ⟨agg,valid,won,?_⟩
  have mentions (keys : List Bytes) (p : Bytes) :
      Mentions tp keys p = Mentions sp keys p :=
    Mentions.congr p same (pub.digest _)
  simp only [Covered,mentions] at covered
  exact covered

end
end P521.Spec.Security.MuSig.AGM.Lazy
