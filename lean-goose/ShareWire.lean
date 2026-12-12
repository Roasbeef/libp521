import ShareModel
import Combine
import SignWire

namespace Perennial
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option exponentiation.threshold 2048
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem decoded_iff (tag : w8) (bs : List w8) (q : Triple) :
    encodedPoint tag bs = some q ↔
      Triple.decoded (UInt8.ofBitVec tag) (transcriptBytes bs) q := by
  unfold encodedPoint
  dsimp only
  split
  · rename_i good
    rw [Option.some.injEq]
    unfold CanLift rootValue rhsValue at good
    unfold Triple.decoded liftTriple rootValue rhsValue
    simp only [show (UInt8.ofBitVec tag - 2).toNat = (tag-W8 2).toNat by rfl,
      show num (transcriptBytes bs) = wideValue bs by rfl,good,_root_.true_and]
    exact eq_comm
  · rename_i bad
    simp only [reduceCtorEq,_root_.false_iff]
    intro h
    unfold CanLift rootValue rhsValue at bad
    unfold Triple.decoded at h
    simp only [show (UInt8.ofBitVec tag - 2).toNat = (tag-W8 2).toNat by rfl,
      show num (transcriptBytes bs) = wideValue bs by rfl] at h
    exact bad h.1

theorem partial_equation_iff (pk u v : Option Triple) (z b e w : Nat) (odd : w64) :
    partialEquation pk u v z b e w odd = true ↔
      ∃ key a c, pk = some key ∧ u = some a ∧ v = some c ∧
        Triple.shareCheck key a c z b e w odd.toNat := by
  have bit : odd.toNat = 0 ↔ odd = 0 :=
    ⟨fun h => BitVec.eq_of_toNat_eq h,fun h => by rw [h]; rfl⟩
  cases pk <;> cases u <;> cases v <;> try simp only [partialEquation,reduceCtorEq,
    _root_.false_and,_root_.and_false,exists_false] <;> done
  simp only [partialEquation,decide_eq_true_eq]
  simp [Triple.shareCheck,negativeTriple,bit]

variable [GooseExts]

def parsedSharePoint (a : GoArray w8 67) (q : Triple) :=
  Triple.decoded (UInt8.ofBitVec (a.arr.headD 0)) (transcriptBytes a.arr.tail) q

-- A checked share supplies all three successful point parses,
-- including both nonce components for this signer.
theorem checked_share_points (keys : List (GoArray w8 67)) (ws : List scalar)
    (ns : List PublicNonce) (t : round) (j : Nat) (x : ShareBytes)
    (h : checkedShare keys ws ns t j x) :
    let pk := keys[j]?.getD (zero_val (GoArray w8 67))
    let pair := ns[j]?.getD (zero_val PublicNonce)
    let w := decodeWords (ws[j]?.getD (zero_val scalar))
    shareValue x < n ∧ ∃ key a c, parsedSharePoint pk key ∧
      parsedSharePoint pair.First' a ∧ parsedSharePoint pair.Second' c ∧
      Triple.shareCheck key a c (shareValue x) (decodeWords t.b') (decodeWords t.e') w
        t.odd'.toNat := by
  obtain ⟨small,eq⟩ := h
  rw [partial_equation_iff] at eq
  obtain ⟨key,a,c,k,u,v,check⟩ := eq
  exact ⟨small,key,a,c,(decoded_iff _ _ _).mp k,(decoded_iff _ _ _).mp u,
    (decoded_iff _ _ _).mp v,check⟩

-- Combine checks every share before verifying the candidate. Recover
-- its exact two halves, including any leading zero bytes in the sum.
theorem combined_signature (sp : Spec.Profile) (g : SigningGroup) (m : List w8)
    (keys : List (GoArray w8 67)) (ws : List scalar) (ns : List PublicNonce)
    (shares : List ShareBytes) (out : GoArray w8 132)
    (h : CombineResult sp g m keys ws ns shares out true) :
    ∃ t, RoundResult sp g m (sumNonces ns) t true ∧ ns.length = keys.length ∧
      shares.length = keys.length ∧ CheckedPrefix keys ws ns t shares shares.length ∧
      transcriptBytes out.arr = transcriptBytes t.r'.arr ++ be 66 (sharesTotal shares) ∧
      Triple.accepts sp (transcriptBytes g.pk'.arr) (transcriptBytes m)
        (transcriptBytes t.r'.arr) (be 66 (sharesTotal shares)) := by
  obtain ⟨t,ok,round,h⟩ := h
  dsimp only at h
  split at h
  case isFalse => cases h.1
  rename_i good
  rw [good.1] at round
  have len := (round_canonical round).2.2.2
  split at round
  case isFalse => cases round.1
  rename_i size
  obtain ⟨sig,wire,check⟩ := h
  split at check
  case isFalse => cases check.1
  rename_i accepted
  have both := split_candidate sig.arr _ _ (by simp [transcriptBytes,len]) wire
  rw [verifyTriple_iff,both.1,both.2] at accepted
  exact ⟨t,round,size,good.2.1,good.2.2,check.2 ▸ wire,accepted⟩

end Perennial
