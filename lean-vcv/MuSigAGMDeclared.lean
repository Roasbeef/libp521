import MuSigAGMOracleGame

/-!
Fix the declaration rule before sampling. Replay the peer's actual
reads in order, then include the verifier's list, weight and challenge
reads. The earlier of a matching raw probe and a verification read
determines the representation. This trace does not log the signer's
internal calls during a move.
-/
namespace P521.Spec.Security.MuSig.AGM.Shared

open OracleComp SchnorrCurve OMDL FirstUse Live.RawChallenge
open Live.RawChallenge.Reservations
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

variable {q m l tail r : Nat}

def verifierReads (sp : Profile) (out : Output) (agg : PackedPoint) : List Step :=
  let keys := out.ctx.keys
  let digest := digestAddress sp.id keys
  let indices := (List.finRange keys.length).filter fun i => i.val != 1
  let weights := indices.map fun i =>
    let x := weightAddress sp keys i
    Step.read x (sp.expand x 66)
  let x := address sp.id (out.message,agg,out.nonce)
  .read digest (sp.expand digest 64) :: weights ++ [.read x (sp.expand x 66)]

theorem verifier_log (sp : Profile) (out : Output) (agg : PackedPoint) (past : List Step) :
    publicLog (past ++ verifierReads sp out agg) = publicLog past := by
  simp [publicLog,verifierReads]

variable (a : Schedule q m l tail) (b : Probes.Player q r) (declare : Declare q)

/-- A represented win now checks a concrete chronological peer trace.
    An unused nonce point cannot enter an earlier representation. -/
def declaredWin (w : World q) (seeds : Fin q → Seed) : Prop :=
  let sp := privateProfile a b w seeds
  let pk := pack (base w.d.val.val)
  let player := Probes.strategy b sp
  let log := NonceTape.play sp w.d seeds (player.move pk) q le_rfl [] []
  let sub := player.submit pk log
  let pairs := OMDL.publish ∘ NonceTape.tape sp w.d seeds
  ∃ agg, eligible sp pk log sub.out = some agg ∧ wins sp pk log sub.out = true ∧
    FirstUse.Covered sp pk (w.d.val • generator) pairs log sub declare
      (Probes.transcript b sp pk log ++ verifierReads sp sub.out agg)

theorem declared_success (w : World q) (seeds : Fin q → Seed)
    (win : declaredWin a b declare w seeds) : success a b w seeds := by
  obtain ⟨_,_,won,ok⟩ := win
  exact ⟨won,ok.represents⟩

theorem declared_bound :
    Pr{let (w,seeds) ← game a}[declaredWin a b declare w seeds] ≤
      cost a (Probes.strategy b) + seedCost a r := by
  refine le_trans ?_ (shared_bound a b)
  exact prEvent_mono _ _ _ fun h => declared_success a b declare h.1 h.2

end
end P521.Spec.Security.MuSig.AGM.Shared
