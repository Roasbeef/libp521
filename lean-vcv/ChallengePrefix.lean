import ShortChallenge
import SchnorrRoute
import SchnorrUniform

/-! A challenge uses the first 32 bytes of a 66-byte oracle cell. The
other 34 bytes must survive for raw probes, even though verification
never sees them. Split the uniform cell by a bijection so the challenge
requires no statistical replacement by a uniform full-field element. -/
namespace P521.Spec.SchnorrRoute

open OracleComp OracleSpec Security SchnorrCurve.Short256
open scoped ENNReal
noncomputable section
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1600000

abbrev Suffix := Fin (256^34)

def splitCell : E × Suffix ≃ ChallengeDraw := finProdFinEquiv

def first32 (u : ChallengeDraw) : E := (splitCell.symm u).1

def complete32 (c : E) : ProbComp ChallengeDraw :=
  (fun v => splitCell (c,v)) <$> ($ᵗ Suffix)

theorem complete32_sound (c : E) (u : ChallengeDraw)
    (h : u ∈ support (complete32 c)) : first32 u = c := by
  rw [complete32, support_map] at h
  obtain ⟨v,_,rfl⟩ := h
  simp [first32]

def uniform32 : ProbComp ChallengeDraw := ($ᵗ E) >>= complete32

theorem uniform32_exact : uniform32 =ᵈ ($ᵗ ChallengeDraw : ProbComp ChallengeDraw) := by
  have h := SampleableType.map_uniformSample_evalDistEq_of_bijective splitCell.bijective
  rw [SampleableType.uniformSample_prod_eq_bind] at h
  simp only [map_bind,Functor.map_map,bind_pure_comp] at h
  exact h

theorem first32_prefix {tail : Nat} (z : Raw tail) :
    num (rawPrefix z 32) % (2^256) = (first32 z.1).val := by
  have pref : rawPrefix z 32 = be 32 (first32 z.1).val := by
    rw [← prefix_consistent z (by decide : 32 ≤ 66),scalarPrefix]
    apply Array.ext
    · simp [be]
    intro i hi hj
    have small : i < 32 := by simpa [be] using hj
    simp only [Array.getElem_extract,be,Array.getElem_map,Array.getElem_range,
      Nat.zero_add,Nat.shiftRight_eq_div_pow]
    change (z.1.val / 2^(8*(66-1-i))).toUInt8 =
      (z.1.val / 256^34 / 2^(8*(32-1-i))).toUInt8
    rw [Nat.div_div_eq_div_mul, show 256^34 = 2^272 by decide, ← pow_add,
      show 272+8*(32-1-i) = 8*(66-1-i) by omega]
  rw [pref,Triple.num_be _ _ (first32 z.1).isLt,Nat.mod_eq_of_lt (first32 z.1).isLt]

end
end P521.Spec.SchnorrRoute
