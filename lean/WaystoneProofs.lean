import Waystone
import PackedProofs

namespace P521.Waystone
open Spec WeierstrassCurve.Affine

set_option exponentiation.threshold 2048

-- Dropping bit 520 from d leaves the 65-byte tail. Only the two
-- permitted headers can restore that bit.
theorem read_secret (d : Nat) (hd : 0 < d) (bound : d < n) :
    readSecret (secret d) = some d := by
  have hn : n < 2^521 := by decide
  have sz : (secret d).size = 66 := by simp [secret, be]
  have small : scalarTag d * 2^520 + d%2^520 < 256^66 := by unfold scalarTag; omega
  unfold readSecret
  rw [sz, secret, Triple.num_be _ _ small]
  unfold scalarTag
  dsimp
  split
  · congr 1
    omega
  · omega

theorem secret_canonical (bs : Bytes) (d : Nat) (h : readSecret bs = some d) :
    0 < d ∧ d < n ∧ secret d = bs := by
  unfold readSecret at h
  dsimp at h
  split at h
  · rename_i ok
    have sz := ok.1
    injection h with hd
    refine ⟨by omega, by omega, ?_⟩
    have eq : scalarTag d * 2^520 + d%2^520 = num bs := by
      have header := ok.2.1
      clear ok
      unfold scalarTag
      rcases header with lo | hi
      · rw [lo] at hd
        have top : d / 2^520 = 0 := by omega
        rw [top]
        omega
      · rw [hi] at hd
        have top : d / 2^520 = 1 := by omega
        rw [top]
        omega
    rw [secret, eq, ← sz, Triple.be_num]
  · contradiction

-- Check the entire header before taking the coordinate and parity.
-- The allowed range for the upper seven bits is exactly {4,5}.
def readPoint (bs : Bytes) : Option J :=
  let top := num bs / 2^521
  if bs.size = 66 ∧ (top = 4 ∨ top = 5) then
    liftX (be 66 (num bs % 2^521)) (top-4)
  else none

theorem read_point (x y : K) (h : curve.Nonsingular x y) :
    readPoint (point ⟨x.val,y.val,1⟩) = some ⟨x.val,y.val,1⟩ := by
  have hx : x.val < p := modulus_eq ▸ x.val_lt
  have hp : p < 2^521 := by decide
  let w := pointWord x.val y.val
  have bound : w < 256^66 := by unfold w pointWord; omega
  have lo : w % 2^521 = x.val := by unfold w pointWord; omega
  have hi : w / 2^521 = 4 + y.val%2 := by unfold w pointWord; omega
  change readPoint (be 66 w) = _
  unfold readPoint
  rw [Triple.num_be _ _ bound, hi, lo]
  have sz : (be 66 w).size = 66 := by simp [be]
  dsimp
  rw [ite_eq_left (by omega), show 4 + y.val%2 - 4 = y.val%2 by omega]
  exact liftX_recovers _ x y h (by simp [be]) (Triple.num_be _ _ (by omega))

theorem point_canonical (bs : Bytes) (q : J) (h : readPoint bs = some q) :
    point q = bs ∧ ∃ x y : K, curve.Nonsingular x y ∧ q = ⟨x.val,y.val,1⟩ := by
  unfold readPoint at h
  dsimp at h
  split at h
  · rename_i ok
    obtain ⟨_,x,y,onCurve,hx,hy,hq⟩ := liftX_sound _ _ _ h
    refine ⟨?_, x, y, onCurve, hq⟩
    rw [Triple.num_be _ _ (by omega)] at hx
    have eq : pointWord x.val y.val = num bs := by unfold pointWord; omega
    rw [hq]
    change be 66 (pointWord x.val y.val) = bs
    rw [eq, ← ok.1, Triple.be_num]
  · contradiction

end P521.Waystone
