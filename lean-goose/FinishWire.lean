import FinishModel
import RoundWire
import PendingSign

namespace Perennial
open P521 P521.Spec
open github_com.roasbeef.libp521.internal.curve

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

theorem local_check_iff (pk u v : GoArray w8 66) (z b e w : Nat) :
    partialEquation (readPoint pk) (readPoint u) (readPoint v) z b e w = true ↔
      Triple.localCheck (transcriptBytes pk.arr) (transcriptBytes u.arr)
        (transcriptBytes v.arr) z b e w := by
  rw [partial_equation_iff]
  simp only [readPoint,decoded_iff,Triple.localCheck]

variable [GooseExts] [DecidableEq PublicNonce]

theorem finish_trace (sp : Spec.Profile) (g : SigningGroup) (i : w64) (early : Bool)
    (m supplied : List w8) (key : GoArray w8 66) (own : PublicNonce)
    (ns : List PublicNonce) (w : scalar) (d k1 k2 : Nat) (finish : GoFunc)
    (out : GoArray w8 66) (ok : Bool)
    (parent : Packed (Triple.accumulate d 105) key true)
    (pair : NonceOutput k1 k2 own finish true)
    (total : w64) (ready : NonceRoster i total total own ns ∧ ns.length = sint.nat g.keys'.len)
    (message : early = true ∨ supplied = m)
    (result : FinishResult sp g i early m supplied key own ns w d k1 k2 out ok) :
    ∃ t valid, RoundResult sp g supplied (sumNonces ns) t valid ∧
      if valid then
        decodeWords t.b' < n ∧
        Triple.finishTrace d k1 k2 (decodeWords t.b') (decodeWords t.e') (decodeWords w)
          (if ok then some (transcriptBytes out.arr) else none)
      else ok = false ∧ out = zero_val (GoArray w8 66) := by
  rw [FinishResult,ite_eq_left (And.intro ready.2 (And.intro ready.1.localPair message))] at result
  obtain ⟨t,valid,round,h⟩ := result
  refine ⟨t,valid,round,?_⟩
  cases valid
  · simpa only [Bool.false_eq_true, _root_.false_and,ite_false] using h
  simp only [ite_true]
  obtain ⟨b,_,_⟩ := round_canonical round
  unfold NonceOutput at pair
  dsimp only at pair h
  split at pair
  · cases pair.1
  refine ⟨b.2,_,_,_,packed_bytes _ _ parent,packed_bytes _ _ pair.2.1,
    packed_bytes _ _ pair.2.2.1,?_⟩
  split at h
  · rename_i accepted
    left
    rw [h.1,h.2]
    exact ⟨(local_check_iff _ _ _ _ _ _ _).mp accepted.2,rfl⟩
  · rename_i rejected
    right
    rw [h.1]
    exact ⟨fun h => rejected ⟨rfl,(local_check_iff _ _ _ _ _ _ _).mpr h⟩,rfl⟩

end Perennial
