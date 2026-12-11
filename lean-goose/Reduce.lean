import FieldAdd

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 Limbs

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

-- A high word starts nine bits into one limb and ends nine bits
-- into the next. The two pieces occupy disjoint ranges.
private def splice (a b : w64) := a >>> W64 9 ||| b <<< W64 55

private theorem splice_eq (a b : w64) :
    (splice a b).toNat = a.toNat / 512 + 2^55 * (b.toNat % 512) := by
  have small := a.isLt
  rw [splice, BitVec.toNat_or, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq',
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, show (W64 9).toNat = 9 by decide,
    show (W64 55).toNat = 55 by decide, Nat.or_comm, Nat.mul_comm,
    show 2^64 = 2^55 * 512 by decide, Nat.mul_mod_mul_left,
    ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.add_comm]

private def atWord (t : List w64) (i : Nat) := t[i]?.getD (W64 0)

private def lower (t : List w64) :=
  [atWord t 0,atWord t 1,atWord t 2,atWord t 3,atWord t 4,atWord t 5,atWord t 6,atWord t 7,
   atWord t 8 &&& W64 511]

private def upper (t : List w64) :=
  [splice (atWord t 8) (atWord t 9),
   splice (atWord t 9) (atWord t 10),
   splice (atWord t 10) (atWord t 11),
   splice (atWord t 11) (atWord t 12),
   splice (atWord t 12) (atWord t 13),
   splice (atWord t 13) (atWord t 14),
   splice (atWord t 14) (atWord t 15),
   splice (atWord t 15) (atWord t 16),
   atWord t 16 >>> W64 9]

private theorem halves (t : List w64) (len : t.length = 18) (h : valOf t < p*p) :
    valOf (lower t) = valOf t % B ∧ valOf (upper t) = valOf t / B := by
  iterate 18
    obtain ⟨x,t,rfl⟩ := List.exists_cons_of_length_pos (l := t)
      (by (try simp only [List.length_cons] at len); omega)
    have := x.isLt
  have empty : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at len; omega)
  subst t
  simp only [upper,lower,atWord,List.getElem?_cons_succ,List.getElem?_cons_zero,
    Option.getD_some,valOf,List.map_cons,List.map_nil,value,splice_eq,BitVec.toNat_and,
    show (W64 511).toNat = 2^9-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.ushiftRight_eq',BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show (W64 9).toNat = 9 by decide,W,p,B] at h ⊢
  constructor <;> omega

-- The low half may equal p. The product bound gives a strict
-- inequality for the high half and hence a sum below twice p.
private theorem fold_product (t : List w64) (len : t.length = 18) (h : valOf t < p*p) :
    let zs := (Limbs.add (lower t) (upper t) (W64 1)).1
    (finish zs).length = 9 ∧ valOf (finish zs) = valOf t % p := by
  obtain ⟨lo,hi⟩ := halves t len h
  obtain ⟨width,eq⟩ := Limbs.add_eq (lower t) (upper t) (W64 1) rfl (by decide)
  rw [show (lower t).length = 9 by rfl] at width eq
  rw [lo,hi,show (W64 1).toNat = 1 by decide] at eq
  rw [← P521.reduce_eq _ h, P521.reduce, P521.finish_eq _ (by unfold p B at *; omega)]
  apply Limbs.finish_eq _ width _ (by unfold p B at *; omega)
  unfold W p B at *
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]


theorem wp_reduce (l : Loc) (t : List w64) (h : valOf t < p*p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       l ↦ array.mk 18 t }}
      (App (Val (@! github_com.roasbeef.libp521.internal.curve.reduce)) (Val #l))
    {{ (r : GoArray w64 9), RET #r; l ↦ array.mk 18 t ∗
        ⌜r.arr.length = 9 ∧ decodeWords r = valOf t % p⌝ }} := by
  wp_start
  wp_auto
  ihave %size := array_len _ _ _ _ $$ Hpre
  have len : t.length = 18 := by omega
  have ⟨lo,hi⟩ := halves t len h
  have boundL : valOf (lower t) ≤ p := by rw [lo]; unfold p B; omega
  have boundH : valOf (upper t) ≤ p := by rw [hi]; unfold p B at *; omega

  -- Read the low limb and splice the high limb before adding the carry.
  wp_apply readArrayWord 18 l (sint.Z (W64 0)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 8)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 9)) _ (by decide) $$ Hpre as Hpre
  wp_apply wp_add64
  wp_apply writeWord z_ptr (sint.Z (W64 0)) _ _ (by decide) $$ z as z
  wp_apply readArrayWord 18 l (sint.Z (W64 1)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 9)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 10)) _ (by decide) $$ Hpre as Hpre
  wp_apply wp_add64
  wp_apply writeWord z_ptr (sint.Z (W64 1)) _ _ (by decide) $$ z as z
  wp_apply readArrayWord 18 l (sint.Z (W64 2)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 10)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 11)) _ (by decide) $$ Hpre as Hpre
  wp_apply wp_add64
  wp_apply writeWord z_ptr (sint.Z (W64 2)) _ _ (by decide) $$ z as z
  wp_apply readArrayWord 18 l (sint.Z (W64 3)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 11)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 12)) _ (by decide) $$ Hpre as Hpre
  wp_apply wp_add64
  wp_apply writeWord z_ptr (sint.Z (W64 3)) _ _ (by decide) $$ z as z
  wp_apply readArrayWord 18 l (sint.Z (W64 4)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 12)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 13)) _ (by decide) $$ Hpre as Hpre
  wp_apply wp_add64
  wp_apply writeWord z_ptr (sint.Z (W64 4)) _ _ (by decide) $$ z as z
  wp_apply readArrayWord 18 l (sint.Z (W64 5)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 13)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 14)) _ (by decide) $$ Hpre as Hpre
  wp_apply wp_add64
  wp_apply writeWord z_ptr (sint.Z (W64 5)) _ _ (by decide) $$ z as z
  wp_apply readArrayWord 18 l (sint.Z (W64 6)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 14)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 15)) _ (by decide) $$ Hpre as Hpre
  wp_apply wp_add64
  wp_apply writeWord z_ptr (sint.Z (W64 6)) _ _ (by decide) $$ z as z
  wp_apply readArrayWord 18 l (sint.Z (W64 7)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 15)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 16)) _ (by decide) $$ Hpre as Hpre
  wp_apply wp_add64
  wp_apply writeWord z_ptr (sint.Z (W64 7)) _ _ (by decide) $$ z as z
  wp_apply readArrayWord 18 l (sint.Z (W64 8)) _ (by decide) $$ Hpre as Hpre
  wp_apply readArrayWord 18 l (sint.Z (W64 16)) _ (by decide) $$ Hpre as Hpre
  wp_apply wp_add64
  wp_apply writeWord z_ptr (sint.Z (W64 8)) _ _ (by decide) $$ z as z

  -- Establish the ten-bit bound before applying the correction proof.
  simp only [List.replicate_succ,List.replicate_zero,List.set_cons_zero,List.set_cons_succ]
  wp_apply readWord z_ptr (sint.Z (W64 8)) _ (by decide) $$ z as z
  wp_apply wp_correction _ (by
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    exact top_sum _ _ _ _ _ (top_word _ rfl boundL) (top_word _ rfl boundH))
  wp_apply readWord z_ptr (sint.Z (W64 8)) _ (by decide) $$ z as z
  wp_apply writeWord z_ptr (sint.Z (W64 8)) _ _ (by decide) $$ z as z
  simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]

  -- Reduce each read before the next subtraction so later borrows
  -- refer to a single word instead of a nested history of array updates.
  wp_apply readWord z_ptr (sint.Z (W64 0)) _ (by decide) $$ z as z
  wp_apply wp_sub64
  wp_apply writeWord z_ptr (sint.Z (W64 0)) _ _ (by decide) $$ z as z
  simp only [List.getElem?_cons_zero,
    Option.getD_some]
  wp_apply readWord z_ptr (sint.Z (W64 1)) _ (by decide) $$ z as z
  wp_apply wp_sub64
  wp_apply writeWord z_ptr (sint.Z (W64 1)) _ _ (by decide) $$ z as z
  simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  wp_apply readWord z_ptr (sint.Z (W64 2)) _ (by decide) $$ z as z
  wp_apply wp_sub64
  wp_apply writeWord z_ptr (sint.Z (W64 2)) _ _ (by decide) $$ z as z
  simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  wp_apply readWord z_ptr (sint.Z (W64 3)) _ (by decide) $$ z as z
  wp_apply wp_sub64
  wp_apply writeWord z_ptr (sint.Z (W64 3)) _ _ (by decide) $$ z as z
  simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  wp_apply readWord z_ptr (sint.Z (W64 4)) _ (by decide) $$ z as z
  wp_apply wp_sub64
  wp_apply writeWord z_ptr (sint.Z (W64 4)) _ _ (by decide) $$ z as z
  simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  wp_apply readWord z_ptr (sint.Z (W64 5)) _ (by decide) $$ z as z
  wp_apply wp_sub64
  wp_apply writeWord z_ptr (sint.Z (W64 5)) _ _ (by decide) $$ z as z
  simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  wp_apply readWord z_ptr (sint.Z (W64 6)) _ (by decide) $$ z as z
  wp_apply wp_sub64
  wp_apply writeWord z_ptr (sint.Z (W64 6)) _ _ (by decide) $$ z as z
  simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  wp_apply readWord z_ptr (sint.Z (W64 7)) _ (by decide) $$ z as z
  wp_apply wp_sub64
  wp_apply writeWord z_ptr (sint.Z (W64 7)) _ _ (by decide) $$ z as z
  simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  wp_apply readWord z_ptr (sint.Z (W64 8)) _ (by decide) $$ z as z
  wp_apply wp_sub64
  wp_apply writeWord z_ptr (sint.Z (W64 8)) _ _ (by decide) $$ z as z

  iapply HΦ
  iframe
  ipureintro
  exact fold_product t len h

end
end Perennial
