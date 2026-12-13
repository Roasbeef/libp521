import Montgomery

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521.Spec

set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def words1088 : List w64 :=
  [W64 0x1163115a61c64ca7, W64 0x18354a564374a642, W64 0x5d4dd6d30791d9dc,
   W64 0x4fb35b72d3402705, W64 0xcff3d142b7756e3a, W64 0x5bcc6d61a8e567bc,
   W64 0x2d8e03d1492d0d45, W64 0x5b5a3afe8c44383d, W64 0x19a]

def words1152 : List w64 :=
  [W64 0x137cd04dcf15dd04, W64 0xf707badce5547ea3, W64 0x12a78d38794573ff,
   W64 0xd3721ef557f75e06, W64 0xdd6e23d82e49c7db, W64 0xcff3d142b7756e3e,
   W64 0x5bcc6d61a8e567bc, W64 0x2d8e03d1492d0d45, W64 0x3d]

theorem words1088_spec : words1088.length = 9 ∧ Limbs.valOf words1088 = 2^1088 % n :=
  by decide +kernel

theorem words1152_spec : words1152.length = 9 ∧ Limbs.valOf words1152 = 2^1152 % n :=
  by decide +kernel

-- The two constants put one or two factors of R into the product.
theorem mont_shift (a : Nat) :
    a * Limbs.valOf words1088 * montInv % n = a * 2^512 % n := by
  rw [words1088_spec.2,Nat.mul_assoc,← Nat.mul_mod_mod,
      show (2^1088 % n * montInv) % n = 2^512 by decide +kernel]

private theorem mont_product (a b : Nat) :
    (a * Limbs.valOf words1152 * montInv % n) * b * montInv % n = a * b % n := by
  rw [words1152_spec.2,Nat.mul_assoc _ b,Nat.mod_mul_mod]
  have rearrange : a * (2^1152 % n) * montInv * (b * montInv) =
      a * b * (2^1152 % n * montInv * montInv) := by ac_rfl
  rw [rearrange,← Nat.mul_mod_mod,
      show (2^1152 % n * montInv * montInv) % n = 1 by decide +kernel,Nat.mul_one]

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_power1088 :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! power1088)) (Val #()))
    {{ RET #(array.mk 9 words1088); True }} := by
  wp_start
  wp_auto
  unfold words1088
  normalizeWords
  wp_end

theorem wp_power1152 :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! power1152)) (Val #()))
    {{ RET #(array.mk 9 words1152); True }} := by
  wp_start
  wp_auto
  unfold words1152
  normalizeWords
  wp_end

-- Only a needs to be reduced. The multiplier b contributes one word
-- at a time, and each word is bounded by the radix of the inner loop.
theorem wp_mont (a b : List w64) (ha : a.length = 9) (hb : b.length = 9)
    (hx : Limbs.valOf a < n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (Val (@! mont)) (Val #(array.mk 9 a))) (Val #(array.mk 9 b)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = Limbs.valOf a * Limbs.valOf b * montInv % n⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_order
  ihave HI : (∃ (i : Nat) (ts : List w64),
      "%Hi" ∷ ⌜i ≤ 9 ∧ Mont.Outer a b i ts⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "t" ∷ t_ptr ↦ array.mk 9 ts) $$ [i t]
  · iexists 0, (List.replicate 9 (W64 0))
    rw [show zero_val (GoArray w64 9) = array.mk 9 (List.replicate 9 (W64 0)) by rfl]
    iframe
    ipureintro
    exact ⟨by decide,Mont.outer_zero a b⟩
  wp_for HI
  obtain ⟨hi,outer⟩ := Hi
  wp_if_destruct
  · have lt : i < 9 := by word
    have pos : sint.Z (W64 ↑i) = (i : Int) := by word
    have range : 0 ≤ sint.Z (W64 ↑i) ∧ sint.Z (W64 ↑i) < 9 := by word
    ihave HJ : (∃ (j : Nat) (xs : List w64) (c : w64),
        "%Hj" ∷ ⌜j ≤ 9 ∧ Mont.Mul a (Mont.digit b i) ts j xs c⌝ ∗
        "j" ∷ j_ptr ↦ W64 j ∗
        "t" ∷ t_ptr ↦ array.mk 9 xs ∗
        "high" ∷ high_ptr ↦ c) $$ [j t high]
    · iexists 0, ts, (W64 0)
      iframe
      ipureintro
      exact ⟨by decide,Mont.mul_zero _ _ _ outer.1⟩
    wp_for HJ
    obtain ⟨hj,acc⟩ := Hj
    wp_if_destruct
    · have idx : sint.Z (W64 ↑j) = (j : Int) := by word
      have live : 0 ≤ sint.Z (W64 ↑j) ∧ sint.Z (W64 ↑j) < 9 := by word
      rw [ite_eq_left live]
      wp_auto
      rw [ite_eq_left live]
      wp_apply readWord a_ptr _ _ live $$ a as a
      rw [ite_eq_left range]
      wp_apply readWord b_ptr _ _ range $$ b as b
      rw [ite_eq_left live]
      wp_apply readWord t_ptr _ _ live $$ t as t
      wp_apply wp_mac as %high %low %hmac
      wp_apply writeWord t_ptr _ _ _ live $$ t as t
      wp_for_post
      iframe
      rw [idx,pos,Int.toNat_natCast,Int.toNat_natCast] at hmac
      rw [idx,Int.toNat_natCast,show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word]
      iexists (j+1), xs.set j low, high
      iframe
      ipureintro
      exact ⟨by word,Mont.mul_step ha (by word) acc hmac⟩
    · have done : j = 9 := by word
      subst j
      wp_apply readWord t_ptr (sint.Z (W64 0)) _ (by decide) $$ t as t
      rw [show orderWords = array.mk 9 orderWords.arr by rfl]
      wp_apply readWord n_ptr (sint.Z (W64 0)) _ (by decide) $$ n as n
      wp_apply readWord t_ptr (sint.Z (W64 0)) _ (by decide) $$ t as t
      wp_apply wp_mac as %first %low %hfirst

      -- The first multiply-add produces a zero low word. The next
      -- eight overwrite the consumed words, one position to the left.
      ihave HK : (∃ (k : Nat) (ys : List w64) (u : w64),
          "%Hk" ∷ ⌜0 < k ∧ k ≤ 9 ∧
            Mont.Red a (Mont.digit b i) ts c (Mont.factor xs) k ys u⌝ ∗
          "j" ∷ j_ptr ↦ W64 k ∗
          "t" ∷ t_ptr ↦ array.mk 9 ys ∗
          "carry" ∷ carry_ptr ↦ u) $$ [j t carry]
      · iexists 1, xs, first
        iframe
        ipureintro
        exact ⟨by decide,by decide,Mont.red_one ha acc hfirst⟩
      wp_for HK
      obtain ⟨hk,hk',red⟩ := Hk
      wp_if_destruct
      · have idx : sint.Z (W64 ↑k) = (k : Int) := by word
        have live : 0 ≤ sint.Z (W64 ↑k) ∧ sint.Z (W64 ↑k) < 9 := by word
        have prev : sint.Z (W64 ↑k - W64 1) = ((k-1 : Nat) : Int) := by word
        have dest : 0 ≤ sint.Z (W64 ↑k - W64 1) ∧ sint.Z (W64 ↑k - W64 1) < 9 := by word
        rw [ite_eq_left dest]
        wp_auto
        rw [ite_eq_left live]
        wp_apply readWord n_ptr _ _ live $$ n as n
        rw [ite_eq_left live]
        wp_apply readWord t_ptr _ _ live $$ t as t
        wp_apply wp_mac as %high %out %hmac
        wp_apply writeWord t_ptr _ _ _ dest $$ t as t
        wp_for_post
        iframe
        rw [idx,Int.toNat_natCast] at hmac
        rw [prev,Int.toNat_natCast,show W64 (k : Int) + W64 1 = W64 ((k+1 : Nat) : Int) by word]
        iexists (k+1), ys.set (k-1) out, high
        iframe
        ipureintro
        exact ⟨by omega,by word,Mont.red_step hk (by word) red hmac⟩
      · have done : k = 9 := by word
        subst k
        wp_apply writeWord t_ptr (sint.Z (W64 8)) _ _ (by decide) $$ t as t
        wp_for_post
        iframe
        rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
        iexists (i+1), ys.set 8 (c+u)
        iframe
        ipureintro
        exact ⟨by omega,Mont.outer_step hb hx lt outer red⟩
  · have done : i = 9 := by word
    subst i
    wp_method_call
    wp_auto
    rw [show orderWords = array.mk 9 orderWords.arr by rfl]
    wp_apply wp_scalar_minus ts orderWords.arr outer.1 (by rfl)
    wp_method_call
    wp_auto
    have width : (Limbs.sub ts orderWords.arr (W64 0)).1.length = 9 :=
      (Limbs.sub_eq ts orderWords.arr (W64 0) (by rw [outer.1]; rfl) (by decide)).1.trans outer.1
    have bit := sub_bit ts orderWords.arr outer.1 (by rfl)
    wp_apply wp_scalar_choose _ _ _ (by exact width) (by exact outer.1) (by exact bit)
    iapply HΦ
    ipureintro
    exact Mont.outer_done hb outer

theorem wp_scalar_mul (a b : List w64) (ha : a.length = 9) (hb : b.length = 9)
    (hx : Limbs.valOf a < n) (hy : Limbs.valOf b < n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! scalar.ty @!! go!"mul")) (Val #(array.mk 9 b)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = Limbs.valOf a * Limbs.valOf b % n⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_power1152
  wp_apply wp_mont a words1152 ha words1152_spec.1 hx as %x %h
  have small : decodeWords x < n := by
    rw [h.2]
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt hy)
  wp_apply wp_mont x.arr b h.1 hb small as %r %hr
  iapply HΦ
  ipureintro
  refine ⟨hr.1,hr.2.trans ?_⟩
  change decodeWords x * _ * _ % _ = _
  rw [h.2,mont_product]

end
end Perennial
