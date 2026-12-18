import PointAdd
import Lookup

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521

set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000
-- Four divides 64, so the shift and mask never need a second limb.
theorem windowValue (xs : List w64) (j : Nat) (v : w64)
    (hv : xs[4*j/64]? = some v) :
    ((v >>> (4*j%64)) &&& W64 15).toNat =
      decodeWords (array.mk 9 xs) / 16^j % 16 := by
  have dvd : 2^(4*j%64)*16 ∣ 2^64 := by
    rw [show 16 = 2^4 by decide, ← Nat.pow_add]
    exact Nat.pow_dvd_pow _ (by omega)
  rw [BitVec.toNat_and,show (W64 15).toNat = 2^4 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,← limb_at xs _ v hv,
    ← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd,Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.div_add_mod,Nat.pow_mul]
  rfl

variable [GooseExts]

-- Rows below n already contain their multiples. Row zero stays unused
-- because lookup returns the identity directly for a zero digit.
private def tableRows (t : List point) (a : Spec.Triple) (n : Nat) :=
  t.length = 16 ∧ pointWidth (t[0]?.getD identityPoint) ∧
  ∀ j, 0 < j → j < n → PointEncodes (t[j]?.getD identityPoint) (a.row j)

private theorem width_of {a : Spec.Triple} {q : point} (h : PointEncodes q a) :
    pointWidth q := ⟨h.1.len,h.2.1.len,h.2.2.len⟩

private theorem extend {t : List point} {a : Spec.Triple} {n : Nat} {q : point}
    (ht : tableRows t a n) (hn : 0 < n) (h : n < 16) (hq : PointEncodes q (a.row n)) :
    tableRows (t.set n q) a (n+1) := by
  obtain ⟨len,z,prev⟩ := ht
  refine ⟨by simpa,?_,?_⟩
  · simpa [List.getElem?_set,show n ≠ 0 by omega] using z
  intro j pos hj
  by_cases e : n = j
  · subst j
    simpa [List.getElem?_set,len,h] using hq
  · simpa [List.getElem?_set,e] using prev j pos (by omega)

private theorem id_encodes : PointEncodes identityPoint ⟨0,1,0⟩ := by
  refine ⟨⟨rfl,?_,rfl⟩,⟨rfl,?_,rfl⟩,⟨rfl,?_,rfl⟩⟩
  · exact (by decide : 0 < p)
  · exact (by decide : 1 < p)
  · exact (by decide : 0 < p)

private theorem full_table {t : List point} {a : Spec.Triple} (ht : tableRows t a 16) :
    ∀ q ∈ t, pointWidth q := by
  intro q h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
  by_cases z : i = 0
  · subst i
    simpa [List.getElem?_eq_getElem hi] using ht.2.1
  · have x := ht.2.2 i (by omega) (by rw [← ht.1]; exact hi)
    rw [List.getElem?_eq_getElem hi,Option.getD_some] at x
    exact width_of x

private theorem selected_row {t : List point} {a : Spec.Triple} (ht : tableRows t a 16)
    (d : Nat) (hd : d < 16) :
    PointEncodes (if d = 0 then identityPoint else t[d]?.getD identityPoint) (a.row d) := by
  split
  · subst d
    rw [Spec.Triple.row]
    exact id_encodes
  · exact ht.2.2 d (by omega) hd

private theorem seed (a : Spec.Triple) (q : point) (hq : PointEncodes q a)
    (k : Nat) (hk : k < 2^521) :
    let bit := BitVec.ofNat 64 (k/2^520%2)
    (bit = 0 ∨ bit = 1) ∧ PointEncodes (if bit = 0 then identityPoint else q)
      (a.scanDigits (k/16^130) 0) := by
  have h : k/2^520 = 0 ∨ k/2^520 = 1 := by omega
  rw [show 16^130 = 2^520 by decide]
  rcases h with h | h
  · rw [h]
    exact ⟨Or.inl rfl,id_encodes⟩
  · rw [h]
    exact ⟨Or.inr rfl,hq⟩

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_point_mul (q : point) (a : Spec.Triple) (xs : List w64)
    (hq : PointEncodes q a) (hx : xs.length = 9) (hk : decodeWords (array.mk 9 xs) < 2^521) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (q @!! point.ty @!! go!"mul")) (Val #(array.mk 9 xs)))
    {{ (r : point), RET #r; ⌜PointEncodes r (a.scanDigits (decodeWords (array.mk 9 xs)) 130)⌝ }} := by
  wp_start
  wp_auto
  let init := List.replicate 16 (zero_val point)
  rw [show zero_val (GoArray point 16) = array.mk 16 init by rfl]
  rw [show sint.Z (W64 1) = 1 by rfl]
  icases array_acc (V := point) table_ptr 1 _ 16 (array.mk 16 init)
    (zero_val point) (by decide) (by rfl) $$ table with ⟨slot,back⟩
  wp_auto
  ispecialize back $$ slot
  irename back => table

  -- Each pass doubles row i and adds the input to fill the next pair.
  ihave HI : (∃ (i : Nat) (t : List point),
      "%Hi" ∷ ⌜1 ≤ i ∧ i ≤ 8 ∧ tableRows t a (2*i)⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "table" ∷ table_ptr ↦ array.mk 16 t) $$ [i table]
  · iexists 1, init.set 1 q
    iframe
    ipureintro
    refine ⟨by decide,by decide,rfl,⟨rfl,rfl,rfl⟩,?_⟩
    intro j pos hj
    rw [show j = 1 by omega,Spec.Triple.row]
    exact hq
  wp_for HI
  obtain ⟨pos,hi,ht⟩ := Hi
  wp_if_destruct
  · have range : 0 ≤ sint.Z (W64 ↑i) ∧ sint.Z (W64 ↑i) < 16 := by word
    have idx : sint.Z (W64 ↑i) = (i : Int) := by word
    have inside : i < t.length := by rw [ht.1]; word
    rw [ite_eq_left range,idx]
    icases array_acc (V := point) table_ptr (i : Int) _ 16 (array.mk 16 t)
      t[i] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem inside)
      $$ table with ⟨slot,back⟩
    wp_auto
    wp_method_call
    wp_auto
    ispecialize back $$ slot
    simp only [Int.toNat_natCast,List.set_getElem_self]
    have hirow := ht.2.2 i pos (by omega)
    rw [List.getElem?_eq_getElem inside,Option.getD_some] at hirow
    wp_apply wp_point_double _ _ hirow as %u %hu
    have twice : sint.Z (W64 2 * W64 ↑i) = ((2*i : Nat) : Int) := by word
    have even : 2*i < t.length := by rw [ht.1]; word
    rw [twice,ite_eq_left (by word)]
    icases array_acc (V := point) table_ptr ((2*i : Nat) : Int) _ 16 (array.mk 16 t)
      t[2*i] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem even)
      $$ back with ⟨slot,back⟩
    wp_auto
    rw [twice,ite_eq_left (by word)]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_point_add _ _ _ _ hu hq as %v %hv
    ispecialize back $$ slot
    simp only [Int.toNat_natCast]
    have odd : sint.Z (W64 2 * W64 ↑i + W64 1) = ((2*i+1 : Nat) : Int) := by word
    rw [odd,ite_eq_left (by word)]
    let t' := t.set (2*i) u
    have more : 2*i+1 < t'.length := by unfold t'; rw [List.length_set,ht.1]; word
    icases array_acc (V := point) table_ptr ((2*i+1 : Nat) : Int) _ 16 (array.mk 16 t')
      t'[2*i+1] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem more)
      $$ back with ⟨slot,back⟩
    wp_auto
    ispecialize back $$ slot
    simp only [Int.toNat_natCast]
    wp_for_post
    iframe
    iexists (i+1), t'.set (2*i+1) v
    rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
    iframe
    ipureintro
    refine ⟨by omega,by word,?_⟩
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    have e : a.row (2*i) = (a.row i).twice := by
      rw [Spec.Triple.row,ite_eq_right (by omega),ite_eq_right (by omega)]
      simp
    have o : a.row (2*i+1) = (a.row i).twice.sum a := by
      rw [Spec.Triple.row,ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [show (2*i+1)/2 = i by omega,show (2*i+1)%2 = 1 by omega]
    exact extend (extend ht (by omega) (by word) (e ▸ hu)) (by omega) (by word) (o ▸ hv)
  · have done : i = 8 := by word
    subst i
    let m := decodeWords (array.mk 9 xs)
    obtain ⟨bit,start⟩ := seed a q hq m hk
    wp_method_call
    wp_auto
    wp_apply wp_scalar_bit xs (W64 520) hx (by decide)
    wp_apply wp_infinity
    rw [← identityPoint.eq_def]
    wp_apply wp_point_choose identityPoint q _ (width_of id_encodes) (width_of hq) bit

    -- With j windows left, the accumulator represents the high bits
    -- above bit 4j-1. The signed Go index reaches -4 when j is zero.
    ihave HJ : (∃ (j : Nat) (v : point),
        "%Hj" ∷ ⌜j ≤ 130 ∧ PointEncodes v (a.scanDigits (m/16^j) (130-j))⌝ ∗
        "i" ∷ i_ptr ↦ W64 (4*(j : Int)-4) ∗
        "r" ∷ r_ptr ↦ v) $$ [i r]
    · iexists 130, (if BitVec.ofNat 64 (m/2^520%2) = 0 then identityPoint else q)
      iframe
      ipureintro
      exact ⟨by decide,start⟩
    wp_for HJ
    obtain ⟨hj,hv⟩ := Hj
    wp_if_destruct
    · have pos : j > 0 := by word
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [show W64 (4*↑(j+1 : Nat)-4) = W64 ↑(4*j : Nat) by word]
      have wi : (W64 ↑(4*j : Nat)).toNat = 4*j := by word
      obtain ⟨div,rem⟩ := word_position (W64 ↑(4*j : Nat)) (by omega)
      rw [wi] at div rem
      rw [div,ite_eq_left (by omega)]
      wp_apply readWord _ _ _ (by omega) $$ k as k
      have inside : 4*j/64 < xs.length := by omega
      rw [Int.toNat_natCast,List.getElem?_eq_getElem inside,Option.getD_some,
        BitVec.ushiftRight_eq',rem]
      let digit := (xs[4*j/64] >>> (4*j%64)) &&& W64 15
      have val : digit.toNat = m / 16^j % 16 :=
        windowValue _ _ _ (List.getElem?_eq_getElem inside)
      have small : digit.toNat < 16 := by omega

      -- Shift by one hexadecimal digit, then add its multiple.
      wp_method_call
      wp_auto
      wp_apply wp_point_double _ _ hv as %v1 %h1
      wp_apply wp_point_double _ _ h1 as %v2 %h2
      wp_apply wp_point_double _ _ h2 as %v3 %h3
      wp_apply wp_point_double _ _ h3 as %v4 %h4
      ihave pre : (isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
          table_ptr ↦ array.mk 16 t) $$ [table]
      · iframe
        iexact Hpkg
      wp_apply wp_lookup table_ptr t digit ht.1 (full_table ht) small $$ pre as table
      have row := selected_row ht digit.toNat small
      wp_method_call
      wp_auto
      wp_apply wp_point_add _ _ _ _ h4 row as %u %hu
      wp_for_post
      iframe
      iexists j,u
      rw [show W64 ↑(4*j : Nat) - W64 4 = W64 (4*(j : Int)-4) by word]
      iframe
      ipureintro
      refine ⟨by omega,?_⟩
      rw [show 130-j = 130-(j+1)+1 by omega,Spec.Triple.scanDigits,
        Nat.div_div_eq_div_mul,← Nat.pow_succ,← val]
      exact hu
    · have zero : j = 0 := by word
      subst j
      iapply HΦ
      ipureintro
      simpa [m] using hv

-- The challenge loop starts at infinity, since all bits above
-- the 64 four-bit windows vanish for inputs below 2^256.
theorem wp_point_mulChallenge (q : point) (a : Spec.Triple) (xs : List w64)
    (hq : PointEncodes q a) (hx : xs.length = 9) (hk : decodeWords (array.mk 9 xs) < 2^256) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (q @!! point.ty @!! go!"mulChallenge")) (Val #(array.mk 9 xs)))
    {{ (r : point), RET #r; ⌜PointEncodes r (a.scanDigits (decodeWords (array.mk 9 xs)) 64)⌝ }} := by
  wp_start
  wp_auto
  let init := List.replicate 16 (zero_val point)
  rw [show zero_val (GoArray point 16) = array.mk 16 init by rfl]
  rw [show sint.Z (W64 1) = 1 by rfl]
  icases array_acc (V := point) table_ptr 1 _ 16 (array.mk 16 init)
    (zero_val point) (by decide) (by rfl) $$ table with ⟨slot,back⟩
  wp_auto
  ispecialize back $$ slot
  irename back => table

  -- Each pass doubles row i and adds the input to fill the next pair.
  ihave HI : (∃ (i : Nat) (t : List point),
      "%Hi" ∷ ⌜1 ≤ i ∧ i ≤ 8 ∧ tableRows t a (2*i)⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "table" ∷ table_ptr ↦ array.mk 16 t) $$ [i table]
  · iexists 1, init.set 1 q
    iframe
    ipureintro
    refine ⟨by decide,by decide,rfl,⟨rfl,rfl,rfl⟩,?_⟩
    intro j pos hj
    rw [show j = 1 by omega,Spec.Triple.row]
    exact hq
  wp_for HI
  obtain ⟨pos,hi,ht⟩ := Hi
  wp_if_destruct
  · have range : 0 ≤ sint.Z (W64 ↑i) ∧ sint.Z (W64 ↑i) < 16 := by word
    have idx : sint.Z (W64 ↑i) = (i : Int) := by word
    have inside : i < t.length := by rw [ht.1]; word
    rw [ite_eq_left range,idx]
    icases array_acc (V := point) table_ptr (i : Int) _ 16 (array.mk 16 t)
      t[i] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem inside)
      $$ table with ⟨slot,back⟩
    wp_auto
    wp_method_call
    wp_auto
    ispecialize back $$ slot
    simp only [Int.toNat_natCast,List.set_getElem_self]
    have hirow := ht.2.2 i pos (by omega)
    rw [List.getElem?_eq_getElem inside,Option.getD_some] at hirow
    wp_apply wp_point_double _ _ hirow as %u %hu
    have twice : sint.Z (W64 2 * W64 ↑i) = ((2*i : Nat) : Int) := by word
    have even : 2*i < t.length := by rw [ht.1]; word
    rw [twice,ite_eq_left (by word)]
    icases array_acc (V := point) table_ptr ((2*i : Nat) : Int) _ 16 (array.mk 16 t)
      t[2*i] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem even)
      $$ back with ⟨slot,back⟩
    wp_auto
    rw [twice,ite_eq_left (by word)]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_point_add _ _ _ _ hu hq as %v %hv
    ispecialize back $$ slot
    simp only [Int.toNat_natCast]
    have odd : sint.Z (W64 2 * W64 ↑i + W64 1) = ((2*i+1 : Nat) : Int) := by word
    rw [odd,ite_eq_left (by word)]
    let t' := t.set (2*i) u
    have more : 2*i+1 < t'.length := by unfold t'; rw [List.length_set,ht.1]; word
    icases array_acc (V := point) table_ptr ((2*i+1 : Nat) : Int) _ 16 (array.mk 16 t')
      t'[2*i+1] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem more)
      $$ back with ⟨slot,back⟩
    wp_auto
    ispecialize back $$ slot
    simp only [Int.toNat_natCast]
    wp_for_post
    iframe
    iexists (i+1), t'.set (2*i+1) v
    rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
    iframe
    ipureintro
    refine ⟨by omega,by word,?_⟩
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    have e : a.row (2*i) = (a.row i).twice := by
      rw [Spec.Triple.row,ite_eq_right (by omega),ite_eq_right (by omega)]
      simp
    have o : a.row (2*i+1) = (a.row i).twice.sum a := by
      rw [Spec.Triple.row,ite_eq_right (by omega),ite_eq_right (by omega)]
      simp [show (2*i+1)/2 = i by omega,show (2*i+1)%2 = 1 by omega]
    exact extend (extend ht (by omega) (by word) (e ▸ hu)) (by omega) (by word) (o ▸ hv)
  · have done : i = 8 := by word
    subst i
    let m := decodeWords (array.mk 9 xs)
    wp_apply wp_infinity
    rw [← identityPoint.eq_def]

    -- With j windows left, the accumulator represents the high bits
    -- above bit 4j-1. The signed Go index reaches -4 when j is zero.
    ihave HJ : (∃ (j : Nat) (v : point),
        "%Hj" ∷ ⌜j ≤ 64 ∧ PointEncodes v (a.scanDigits (m/16^j) (64-j))⌝ ∗
        "i" ∷ i_ptr ↦ W64 (4*(j : Int)-4) ∗
        "r" ∷ r_ptr ↦ v) $$ [i r]
    · iexists 64, identityPoint
      iframe
      ipureintro
      refine ⟨by decide,?_⟩
      have top : m / 16^64 = 0 := Nat.div_eq_of_lt (by
        rw [show 16^64 = 2^256 by decide]
        exact hk)
      rw [top,show 64-64 = 0 by decide]
      change PointEncodes identityPoint ⟨0,1,0⟩
      exact id_encodes
    wp_for HJ
    obtain ⟨hj,hv⟩ := Hj
    wp_if_destruct
    · have pos : j > 0 := by word
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [show W64 (4*↑(j+1 : Nat)-4) = W64 ↑(4*j : Nat) by word]
      have wi : (W64 ↑(4*j : Nat)).toNat = 4*j := by word
      obtain ⟨div,rem⟩ := word_position (W64 ↑(4*j : Nat)) (by omega)
      rw [wi] at div rem
      rw [div,ite_eq_left (by omega)]
      wp_apply readWord _ _ _ (by omega) $$ k as k
      have inside : 4*j/64 < xs.length := by omega
      rw [Int.toNat_natCast,List.getElem?_eq_getElem inside,Option.getD_some,
        BitVec.ushiftRight_eq',rem]
      let digit := (xs[4*j/64] >>> (4*j%64)) &&& W64 15
      have val : digit.toNat = m / 16^j % 16 :=
        windowValue _ _ _ (List.getElem?_eq_getElem inside)
      have small : digit.toNat < 16 := by omega

      -- Shift by one hexadecimal digit, then add its multiple.
      wp_method_call
      wp_auto
      wp_apply wp_point_double _ _ hv as %v1 %h1
      wp_apply wp_point_double _ _ h1 as %v2 %h2
      wp_apply wp_point_double _ _ h2 as %v3 %h3
      wp_apply wp_point_double _ _ h3 as %v4 %h4
      ihave pre : (isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
          table_ptr ↦ array.mk 16 t) $$ [table]
      · iframe
        iexact Hpkg
      wp_apply wp_lookup table_ptr t digit ht.1 (full_table ht) small $$ pre as table
      have row := selected_row ht digit.toNat small
      wp_method_call
      wp_auto
      wp_apply wp_point_add _ _ _ _ h4 row as %u %hu
      wp_for_post
      iframe
      iexists j,u
      rw [show W64 ↑(4*j : Nat) - W64 4 = W64 (4*(j : Int)-4) by word]
      iframe
      ipureintro
      refine ⟨by omega,?_⟩
      rw [show 64-j = 64-(j+1)+1 by omega,Spec.Triple.scanDigits,
        Nat.div_div_eq_div_mul,← Nat.pow_succ,← val]
      exact hu
    · have zero : j = 0 := by word
      subst j
      iapply HΦ
      ipureintro
      simpa [m] using hv

end
end Perennial
