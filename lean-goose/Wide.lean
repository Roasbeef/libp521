import ScalarOps

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521.Spec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000

-- Interpret the prefix with the same byte order as the protocol oracle.
def wideValue (bs : List w8) := num (bs.map UInt8.ofBitVec).toArray

private theorem append_byte (bs : List w8) (i : Nat) (hi : i < bs.length) :
    wideValue (bs.take (i+1)) = wideValue (bs.take i) * 256 + bs[i].toNat := by
  unfold wideValue num
  rw [List.take_succ_eq_append_getElem hi,← Array.foldl_toList,← Array.foldl_toList]
  simp only [List.map_append,List.map_cons,List.map_nil,
    List.foldl_append,List.foldl_cons,List.foldl_nil,UInt8.toNat_ofBitVec]

private theorem next_bit (t z j : Nat) (hz : z = t/2^(j+1)%n) :
    ((z+z)%n + t/2^j%2)%n = t/2^j%n := by
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul] at hz
  have double (x : Nat) : (x%n+x%n)%n = (x+x)%n := by
    rw [Nat.mod_add_mod,Nat.add_mod_mod]
  rw [hz,double,Nat.mod_add_mod]
  congr 1
  omega

private theorem byte_bit (t j : Nat) (hj : j < 8) (v : w8) :
    (t * 256 + v.toNat)/2^j%2 = v.toNat/2^j%2 := by
  have dvd : 2^j*2 ∣ 256 := by
    rw [← Nat.pow_succ,show 256 = 2^8 by decide]
    exact Nat.pow_dvd_pow _ hj
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mod_of_dvd _ dvd,
      Nat.mul_add_mod',Nat.mod_eq_of_lt v.isLt,Nat.mod_mul_right_div_self]

-- A singleton array literal puts the extracted bit in the low limb.
private def bitWords (b : w8) (j : Nat) : List w64 :=
  (List.replicate 9 (zero_val w64)).set 0
    (W64 (uint.Z (b >>> W64 (↑j.succ - 1) &&& W8 1)))

private theorem bit_value (b : w8) (j : Nat) (hj : j < 8) :
    Limbs.valOf (bitWords b j) = b.toNat/2^j%2 := by
  have idx : (W64 (↑j.succ - 1)).toNat = j := by word
  change (W64 (uint.Z (b >>> W64 (↑j.succ - 1) &&& W8 1))).toNat + 0 = _
  rw [Nat.add_zero,BitVec.ushiftRight_eq',idx]
  simp only [uint.Z,W64,BitVec.toNat_ofInt,BitVec.toNat_and,
    show (W8 1).toNat = 1 by decide,Nat.and_one_is_mod,
    BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_reduceWide (bs : List w8) (len : bs.length = 98) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! reduceWide)) (Val #(array.mk 98 bs)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧ decodeWords r = wideValue bs % n⌝ }} := by
  wp_start
  wp_auto

  -- At the start of each outer iteration, z contains the residue of
  -- the complete bytes before i.
  ihave HI : (∃ (i : Nat) (xs : List w64),
      "%Hi" ∷ ⌜i ≤ 98 ∧ xs.length = 9 ∧ Limbs.valOf xs = wideValue (bs.take i)%n⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "z" ∷ z_ptr ↦ array.mk 9 xs) $$ [i z]
  · iexists 0, (List.replicate 9 (zero_val w64))
    rw [show zero_val (GoArray w64 9) = array.mk 9 (List.replicate 9 (zero_val w64)) by rfl]
    iframe
    ipureintro
    exact ⟨by decide,rfl,rfl⟩
  wp_for HI
  obtain ⟨hi,lx,hx⟩ := Hi
  wp_if_destruct
  · have inside : i < bs.length := by word
    let t := wideValue (bs.take (i+1))
    have prev : t / 2^8 = wideValue (bs.take i) := by
      unfold t
      rw [append_byte bs i inside]
      have h := bs[i].isLt
      omega

    -- With j bits left in this byte, the prefix including it is t.
    -- Dropping j low bits leaves exactly what the code has processed.
    ihave HJ : (∃ (j : Nat) (ys : List w64),
        "%Hj" ∷ ⌜j ≤ 8 ∧ ys.length = 9 ∧ Limbs.valOf ys = t/2^j%n⌝ ∗
        "j" ∷ j_ptr ↦ W64 ((j : Int)-1) ∗
        "z" ∷ z_ptr ↦ array.mk 9 ys) $$ [j z]
    · iexists 8, xs
      rw [show W64 ((8 : Nat) - (1 : Int)) = W64 7 by rfl,prev]
      iframe
      ipureintro
      exact ⟨by decide,lx,hx⟩
    wp_for HJ
    obtain ⟨hj,ly,hy⟩ := Hj
    wp_if_destruct
    · have pos : 0 < j := by word
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have idx : sint.Z (W64 ↑i) = (i : Int) := by word
      rw [idx,ite_eq_left (by omega)]
      icases array_acc (V := w8) buf_ptr (i : Int) _ 98 (array.mk 98 bs)
        bs[i] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem inside)
        $$ buf with ⟨Hbyte,Hbuf⟩
      wp_apply IntoValTyped.wp_load (t := go.byte) _ _ _ $$ Hbyte as Hbyte
      ispecialize Hbuf $$ Hbyte
      simp only [Int.toNat_natCast,List.set_getElem_self]

      -- The two scalar additions double the prefix and add one bit.
      wp_method_call
      wp_auto
      have small : Limbs.valOf ys < n := hy ▸ Nat.mod_lt _ (by decide)
      wp_apply wp_scalar_add ys ys ly ly (by omega) as %hd
      have reduced : Limbs.valOf (Limbs.scalarAdd ys ys) < n := hd.2 ▸ Nat.mod_lt _ (by decide)
      have bit := bit_value bs[i] j (by omega)
      have smallBit : Limbs.valOf (bitWords bs[i] j) < n := by
        rw [bit]
        unfold n
        omega
      rw [← bitWords]
      wp_apply wp_scalar_add _ _ hd.1 (by rfl) (by omega) as %hs
      wp_for_post
      iframe
      iexists j, _
      rw [show W64 (↑j.succ - 1) - W64 1 = W64 (↑j - 1) by word]
      iframe
      ipureintro
      refine ⟨by omega,hs.1,?_⟩
      have hbit : t/2^j%2 = bs[i].toNat/2^j%2 := by
        unfold t
        rw [append_byte bs i inside,byte_bit _ _ (by omega)]
      rw [hs.2,hd.2,bit,← hbit]
      exact next_bit _ _ _ hy
    · have done : j = 0 := by word
      subst j
      wp_for_post
      iframe
      iexists (i+1),ys
      rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
      iframe
      ipureintro
      exact ⟨by omega,ly,by simpa [t] using hy⟩
  · have done : i = 98 := by word
    iapply HΦ
    ipureintro
    rw [List.take_of_length_le (by omega)] at hx
    exact ⟨lx,hx⟩

end
end Perennial
