import WideScalar
import VCVio.OracleComp.Constructions.SampleableType.ZMod

/-! One fresh uniform 98-byte challenge answer. No assertion about the
    number of fresh points, repeated queries, or raw XOF prefixes. -/

namespace P521.Spec.Security

open scoped ENNReal

noncomputable section

local instance : NeZero n := ⟨by decide⟩
local instance : SampleableType (ZMod n) := SampleableType.ofFintype _
local instance : MeasurableSpace (ZMod n) := ⊤
local instance : MeasurableSingletonClass (ZMod n) := ⟨fun _ => trivial⟩

abbrev ChallengeDraw := Fin (256^98)

def reducedChallenge (u : ChallengeDraw) : ZMod n :=
  ((num (wideBytes u).val % n : ℕ) : ZMod n)

theorem reducedChallenge_eq (u : ChallengeDraw) :
    reducedChallenge u = (u.val : ZMod n) := by
  have value := congrArg Fin.val (wideIndex_bytes u)
  change num (wideBytes u).val = u.val at value
  rw [reducedChallenge, value, ZMod.natCast_mod]

theorem challenge_tv :
    measureETVDist (reducedChallenge <$> ($ᵗ ChallengeDraw)) ($ᵗ ZMod n) =
      ((256^98 % n * (n - 256^98 % n) : ℕ) : ℝ≥0∞) / (n * (256^98 : ℕ)) := by
  simp only [show reducedChallenge = (fun u : ChallengeDraw => (u.val : ZMod n)) from
    funext reducedChallenge_eq]
  exact SampleableType.measureETVDist_natCast_uniformSample_zmod (256^98) n

end

end P521.Spec.Security
