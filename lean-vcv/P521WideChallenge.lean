import WideScalar
import VCVio.OracleComp.Constructions.SampleableType.ZMod

/-! One fresh uniform 66-byte challenge answer. No assertion about the
    number of fresh points, repeated queries, or raw XOF prefixes. -/

namespace P521.Spec.Security

open scoped ENNReal

noncomputable section

local instance : NeZero n := ⟨by decide⟩
local instance : SampleableType (ZMod n) := SampleableType.ofFintype _
local instance : MeasurableSpace (ZMod n) := ⊤
local instance : MeasurableSingletonClass (ZMod n) := ⟨fun _ => trivial⟩

abbrev ChallengeDraw := Fin (256^66)

def reducedChallenge (u : ChallengeDraw) : ZMod n :=
  ((num (wideBytes u).val % n : ℕ) : ZMod n)

theorem reducedChallenge_eq (u : ChallengeDraw) :
    reducedChallenge u = (u.val : ZMod n) := by
  have value := congrArg Fin.val (wideIndex_bytes u)
  change num (wideBytes u).val = u.val at value
  rw [reducedChallenge, value, ZMod.natCast_mod]

-- The old and new profiles share the same counting argument. A fresh
-- draw of k bytes has exactly 256^k possible integer values.
theorem reduction_tv (k : ℕ) :
    measureETVDist ((fun u : Fin (256^k) => (u.val : ZMod n)) <$> ($ᵗ Fin (256^k)))
        ($ᵗ ZMod n) =
      ((256^k % n * (n - 256^k % n) : ℕ) : ℝ≥0∞) / (n * (256^k : ℕ)) :=
  SampleableType.measureETVDist_natCast_uniformSample_zmod (256^k) n

-- Cross-multiplication makes the comparison exact, with no floating
-- point rounding in the kernel. The two gaps are each per fresh draw.
theorem draw_comparison :
    let M := 256^66
    let r := M % n
    let V := 256^98
    let s := V % n
    M / n = 128 ∧ r = 128 * (2^521 - n) ∧
      r * (n-r) * 2^262 < n*M ∧ n*M < r * (n-r) * 2^263 ∧
      s * (n-s) * 2^265 < n*V ∧ n*V < s * (n-s) * 2^266 := by
  decide +kernel

theorem challenge_tv :
    measureETVDist (reducedChallenge <$> ($ᵗ ChallengeDraw)) ($ᵗ ZMod n) =
      ((256^66 % n * (n - 256^66 % n) : ℕ) : ℝ≥0∞) / (n * (256^66 : ℕ)) := by
  simp only [show reducedChallenge = (fun u : ChallengeDraw => (u.val : ZMod n)) from
    funext reducedChallenge_eq]
  exact reduction_tv 66

end

end P521.Spec.Security
