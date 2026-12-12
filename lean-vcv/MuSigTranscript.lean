import MuSigShare

namespace P521.Spec.Security.MuSig

open SchnorrCurve DiffieHellman OracleComp
open scoped ENNReal

/-- A public signing transcript and the position of the signer to examine. -/
structure Transcript where
  keys : List Bytes
  pairs : List Bytes
  shares : List Bytes
  message : Bytes
  signature : Bytes
  slot : Nat

/-- Recompute the roster and round from the wire bytes. Require the shares
    to combine to the signature in the transcript. -/
def Transcript.read (t : Transcript) (sp : Profile) : Option ShareRow := do
  let g ← roster sp t.keys
  guard (combine sp g t.message t.pairs t.shares = some t.signature)
  let r ← prepare sp g t.message t.pairs
  let raw ← t.shares[t.slot]?
  return ⟨g, r, t.slot, raw⟩

/-- A malformed roster, a failed combination, a different signature or
    a missing share rules out a row. The extra preparation in read cannot
    reject a round that already passed combination. -/
theorem Transcript.read_iff (t : Transcript) (sp : Profile) :
    (∃ row, t.read sp = some row) ↔
      (roster sp t.keys).bind (fun g => combine sp g t.message t.pairs t.shares) =
        some t.signature ∧ t.slot < t.shares.length := by
  cases made : roster sp t.keys with
  | none => simp [read,made]
  | some g =>
    rw [Option.bind_some]
    by_cases ok : combine sp g t.message t.pairs t.shares = some t.signature
    · have done := ok
      unfold combine at done
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨r,prep,_⟩ := Option.bind_eq_some_iff.mp rest
      by_cases pos : t.slot < t.shares.length
      · simp [read,made,ok,prep,pos]
      · simp [read,made,ok,pos]
    · simp [read,made,guard,ok]

structure TranscriptFork where
  a : Transcript
  b : Transcript
  c : Transcript

namespace TranscriptFork

def wins (t : TranscriptFork) (sp : Profile) (p : Point) : Prop :=
  ∃ a b c, t.a.read sp = some a ∧ t.b.read sp = some b ∧ t.c.read sp = some c ∧
    (ShareFork.mk a b c).wins p

def extract (t : TranscriptFork) (sp : Profile) : Scalar :=
  match t.a.read sp, t.b.read sp, t.c.read sp with
  | some a, some b, some c => (ShareFork.mk a b c).extract
  | _, _, _ => 0

theorem extract_correct {t : TranscriptFork} {sp : Profile} {p : Point}
    (win : t.wins sp p) : (t.extract sp) • generator = p := by
  obtain ⟨a, b, c, ha, hb, hc, fork⟩ := win
  rw [extract, ha, hb, hc]
  exact ShareFork.extract_correct fork

noncomputable section

local instance : SampleableType Scalar := SampleableType.ofFintype _

def solver (sp : Profile) (adv : Point → ProbComp TranscriptFork) :
    DLogAdversary Scalar Point :=
  fun _ p => (·.extract sp) <$> adv p

/-- The adversary sees the public key. It must supply all three transcripts
    and identify the signer in each one. -/
theorem success_le_dlog (sp : Profile) (adv : Point → ProbComp TranscriptFork) :
    Pr{let d ← $ᵗ Scalar; let t ← adv (d • generator)}[t.wins sp (d • generator)] ≤
      Pr{let ok ← dlogExperiment generator (solver sp adv)}[ok = true] := by
  let experiment : ProbComp (Scalar × TranscriptFork) := do
    let d ← $ᵗ Scalar
    let t ← adv (d • generator)
    return (d, t)
  have bound := prEvent_mono experiment (fun x => x.2.wins sp (x.1 • generator))
    (fun x => x.2.extract sp = x.1) (fun _ win => generator_bijective.1 (extract_correct win))
  simpa only [experiment, dlogExperiment, solver, monad_norm, Function.comp_def, decide_eq_true_eq]
    using bound

end

end TranscriptFork

end P521.Spec.Security.MuSig
