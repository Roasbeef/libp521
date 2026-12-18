import WideScalar
import VCVio.OracleComp.Constructions.SampleableType.ZMod

/-! The low 521 bits of one fresh 66-byte scalar draw. No assertion about the
    number of fresh points, repeated queries, or raw XOF prefixes. -/

namespace P521.Spec.Security

open scoped ENNReal
open OracleComp
set_option exponentiation.threshold 2048

noncomputable section

local instance : NeZero n := ⟨by decide⟩
local instance : SampleableType (ZMod n) := SampleableType.ofFintype _
local instance : MeasurableSpace (ZMod n) := ⊤
local instance : MeasurableSingletonClass (ZMod n) := ⟨fun _ => trivial⟩

abbrev ChallengeDraw := Fin (256^66)

def reducedChallenge (u : ChallengeDraw) : ZMod n :=
  ((num (wideBytes u).val % 2^521 % n : ℕ) : ZMod n)

theorem reducedChallenge_eq (u : ChallengeDraw) :
    reducedChallenge u = ((u.val % 2^521 : Nat) : ZMod n) := by
  have value := congrArg Fin.val (wideIndex_bytes u)
  change num (wideBytes u).val = u.val at value
  rw [reducedChallenge, value, ZMod.natCast_mod]

/-- The seven ignored high bits remain part of the raw oracle response. -/
def low521 (u : ChallengeDraw) : Fin (2^521) :=
  ⟨u.val % 2^521,Nat.mod_lt _ (by decide)⟩

theorem low521_uniform :
    low521 <$> ($ᵗ ChallengeDraw) =ᵈ ($ᵗ Fin (2^521) : ProbComp _) := by
  let split : Fin 128 × Fin (2^521) ≃ ChallengeDraw := finProdFinEquiv
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective split.symm.bijective).map
    Prod.snd
  rw [Functor.map_map,SampleableType.uniformSample_prod_eq_bind] at h
  refine h.trans ?_
  let : MeasurableSpace (Fin (2^521)) := ⊤
  apply EvalDistEq.of_evalDist_eq
  simp only [map_bind,map_pure,bind_pure]
  exact OracleComp.evalDist_bind_const _ _

-- A fresh draw of k bytes has exactly 256^k possible integer values.
theorem reduction_tv (k : ℕ) :
    measureETVDist ((fun u : Fin (256^k) => (u.val : ZMod n)) <$> ($ᵗ Fin (256^k)))
        ($ᵗ ZMod n) =
      ((256^k % n * (n - 256^k % n) : ℕ) : ℝ≥0∞) / (n * (256^k : ℕ)) :=
  SampleableType.measureETVDist_natCast_uniformSample_zmod (256^k) n

-- Compare the masked draw with the earlier 66- and 98-byte reductions.
-- Cross-multiplication gives exact bounds on each per-draw distance.
theorem draw_comparison :
    let T := 2^521
    let t := T % n
    let M := 256^66
    let r := M % n
    let V := 256^98
    let s := V % n
    T / n = 1 ∧ t = T - n ∧
      t * (n-t) * 2^262 < n*T ∧ n*T < t * (n-t) * 2^263 ∧
      M / n = 128 ∧ r = 128 * (2^521 - n) ∧
      r * (n-r) * 2^262 < n*M ∧ n*M < r * (n-r) * 2^263 ∧
      s * (n-s) * 2^265 < n*V ∧ n*V < s * (n-s) * 2^266 := by
  decide +kernel

theorem reducedChallenge_law :
    reducedChallenge <$> ($ᵗ ChallengeDraw) =ᵈ
      (fun u : Fin (2^521) => (u.val : ZMod n)) <$> ($ᵗ Fin (2^521)) := by
  have h := low521_uniform.map (fun u => (u.val : ZMod n))
  rw [Functor.map_map] at h
  simp only [show reducedChallenge = (fun u => ((low521 u).val : ZMod n)) from
    funext reducedChallenge_eq]
  exact h

theorem challenge_tv :
    measureETVDist (reducedChallenge <$> ($ᵗ ChallengeDraw)) ($ᵗ ZMod n) =
      ((2^521 % n * (n - 2^521 % n) : ℕ) : ℝ≥0∞) / (n * (2^521 : ℕ)) := by
  rw [measureETVDist,reducedChallenge_law.evalDist_eq]
  exact SampleableType.measureETVDist_natCast_uniformSample_zmod (2^521) n

end

end P521.Spec.Security
