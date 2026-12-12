import BuildRows
import SignedDigit

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521.Spec P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- The caller supplies a share of the global pointer and its table.
-- Each iteration borrows a single row and restores it before advancing.
theorem wp_mulBase (dq : DFrac) (l : Loc) (ts : List (GoArray point 16))
    (xs : List w64) (hx : xs.length = 9) (ht : built ts 105) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
        globalAddr generatorRows ↦{dq} l ∗ l ↦{dq} array.mk 105 ts }}
      (App (Val (@! mulBase)) (Val #(array.mk 9 xs)))
    {{ (r : point), RET #r; globalAddr generatorRows ↦{dq} l ∗ l ↦{dq} array.mk 105 ts ∗
        ⌜PointEncodes r (Triple.accumulate (decodeWords (array.mk 9 xs)) 105)⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_infinity
  icases Hpre with ⟨glob,rows⟩
  let m := decodeWords (array.mk 9 xs)

  -- The incoming carry is the sign bit of the previous window.
  ihave HI : (∃ (i : Nat) (q : point),
      "%Hi" ∷ ⌜i ≤ 105 ∧ PointEncodes q (Triple.accumulate m i)⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "carry" ∷ carry_ptr ↦ BitVec.ofNat 64 (carryIn m i) ∗
      "r" ∷ r_ptr ↦ q) $$ [i carry r]
  · iexists 0,identityPoint
    rw [← identityPoint.eq_def]
    iframe
    ipureintro
    exact ⟨by decide,⟨rfl,by exact (by decide : 0 < P521.p),rfl⟩,
      ⟨rfl,by exact (by decide : 1 < P521.p),rfl⟩,
      ⟨rfl,by exact (by decide : 0 < P521.p),rfl⟩⟩
  wp_for HI
  obtain ⟨hi,hq⟩ := Hi
  wp_if_destruct
  · have pos : i < 105 := by word
    have idx : (W64 5 * W64 ↑i).toNat = 5*i := by word
    have hc := carry_bound m i
    have small : (BitVec.ofNat 64 (carryIn m i)).toNat = carryIn m i := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    wp_apply wp_signedDigit xs (W64 5 * W64 ↑i) (BitVec.ofNat 64 (carryIn m i)) hx
      (by omega) (by omega)
    have eq : sint.Z (W64 ↑i) = (i : Int) := by word
    rw [idx,small,Nat.pow_mul,show 2^5 = 32 by decide,eq,ite_eq_left (by omega)]

    -- The last iteration starts at bit 520 and reads row 104.
    have inside : i < ts.length := by rw [ht.1]; exact pos
    icases array_acc (V := GoArray point 16) l (i : Int) _ 105 (array.mk 105 ts)
      ts[i] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem inside)
      $$ rows with ⟨row,back⟩
    have hr := ht.2 i pos
    rw [List.getElem?_eq_getElem inside,Option.getD_some] at hr
    let x := m/32^i
    let d := BitVec.ofNat 64 (magnitude x (carryIn m i))
    let sign := BitVec.ofNat 64 (signBit x)
    have mag : magnitude x (carryIn m i) ≤ 16 := by unfold magnitude signBit; split <;> omega
    have dval : d.toNat = magnitude x (carryIn m i) := by
      unfold d
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have sval : sign.toNat = signBit x := by
      unfold sign signBit
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have hs : sign = 0 ∨ sign = 1 := by
      have h : signBit x = 0 ∨ signBit x = 1 := by unfold signBit; omega
      unfold sign
      rcases h with h|h <;> rw [h] <;> decide
    let loc := arrayIndexRef (GoArray point 16) (i : Int) l
    ihave pre : (isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
        loc ↦{dq} array.mk 16 ts[i].arr) $$ [row]
    · iframe
      iexact Hpkg
    wp_auto
    wp_apply wp_signed_row dq loc _ _ d sign hr (by omega) hs $$ pre as %u ⟨row,%hu⟩
    wp_method_call
    wp_auto
    wp_apply wp_point_add _ _ _ _ hq hu as %v %hv

    -- Restore the original array value before closing the loop.
    ihave original : (loc ↦{dq} ts[i]) $$ [row]
    · iexact row
    ispecialize back $$ original
    simp only [Int.toNat_natCast,List.set_getElem_self]
    wp_for_post
    iframe
    iexists (i+1),v
    rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word,carryIn]
    iframe
    ipureintro
    rw [dval,sval] at hv
    exact ⟨by omega,hv⟩
  · have done : i = 105 := by word
    subst i
    iapply HΦ
    iframe
    ipureintro
    exact hq

end
end Perennial
