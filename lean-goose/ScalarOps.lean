import FieldAdd

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

-- The scalar loops visit the destination in increasing index order.
-- Keep the partially written array and the flag for the next word.
private def minusPrefix (a b : List w64) : Nat → List w64 × w64
  | 0 => (List.replicate 9 (zero_val w64),zero_val w64)
  | j+1 =>
    let prev := minusPrefix a b j
    let x := a[j]?.getD (W64 0)
    let y := b[j]?.getD (W64 0)
    (prev.1.set j (x-y-prev.2),borrow64 x y prev.2)

private theorem minus_done (a b : List w64) (ha : a.length = 9) (hb : b.length = 9) :
    minusPrefix a b 9 = Limbs.sub a b (W64 0) := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,rfl⟩ := nine a ha
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,rfl⟩ := nine b hb
  rfl

private def choosePrefix (a b : List w64) (bit : w64) : Nat → List w64
  | 0 => List.replicate 9 (zero_val w64)
  | j+1 =>
    let x := a[j]?.getD (W64 0)
    let y := b[j]?.getD (W64 0)
    (choosePrefix a b bit j).set j (if bit = 0 then x else y)

private theorem choose_done (a b : List w64) (bit : w64)
    (ha : a.length = 9) (hb : b.length = 9) :
    choosePrefix a b bit 9 = if bit = 0 then a else b := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,rfl⟩ := nine a ha
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,rfl⟩ := nine b hb
  split <;> rename_i h <;> simp only [choosePrefix,h,↓reduceIte] <;> rfl

private def addPrefix (a b : List w64) : Nat → List w64 × w64
  | 0 => (List.replicate 9 (zero_val w64),zero_val w64)
  | j+1 =>
    let prev := addPrefix a b j
    let x := a[j]?.getD (W64 0)
    let y := b[j]?.getD (W64 0)
    (prev.1.set j (x+y+prev.2),carry64 x y prev.2)

private theorem add_done (a b : List w64) (ha : a.length = 9) (hb : b.length = 9) :
    addPrefix a b 9 = Limbs.add a b (W64 0) := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,rfl⟩ := nine a ha
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,rfl⟩ := nine b hb
  rfl

-- Two nine-word inputs can differ by less than one full radix-2^576
-- unit. The high borrow therefore fits in a single bit.
private theorem sub_bit (a b : List w64) (ha : a.length = 9) (hb : b.length = 9) :
    let u := (Limbs.sub a b (W64 0)).2
    u = 0 ∨ u = 1 := by
  obtain ⟨len,eq⟩ := Limbs.sub_eq a b (W64 0) (by omega) (by decide)
  have hd := Limbs.bound (Limbs.sub a b (W64 0)).1
  have hy := Limbs.bound b
  rw [len,ha] at hd
  rw [hb] at hy
  rw [ha,show (W64 0).toNat = 0 by decide] at eq
  unfold P521.W at *
  have h : (Limbs.sub a b (W64 0)).2.toNat ≤ 1 := by omega
  dsimp only
  by_cases hz : (Limbs.sub a b (W64 0)).2.toNat = 0
  · left
    exact BitVec.eq_of_toNat_eq hz
  · right
    apply BitVec.eq_of_toNat_eq
    change _ = 1
    omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option maxHeartbeats 1200000

-- Subtraction returns the wrapped nine-word difference and final
-- borrow. Limbs.sub_eq relates both outputs to the input integers.
theorem wp_scalar_minus (a b : List w64) (ha : a.length = 9) (hb : b.length = 9) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! scalar.ty @!! go!"minus")) (Val #(array.mk 9 b)))
    {{ RET (PairV #(array.mk 9 (Limbs.sub a b (W64 0)).1)
                  #((Limbs.sub a b (W64 0)).2)); True }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (j : Nat),
      "%Hj" ∷ ⌜j ≤ 9⌝ ∗
      "i" ∷ i_ptr ↦ W64 j ∗
      "z" ∷ z_ptr ↦ array.mk 9 (minusPrefix a b j).1 ∗
      "borrow" ∷ borrow_ptr ↦ (minusPrefix a b j).2) $$ [i z borrow]
  · iexists 0
    simp only [minusPrefix]
    iframe
    ipureintro
    decide
  wp_for HI
  wp_if_destruct
  · have idx : sint.Z (W64 ↑j) = (j : Int) := by word
    have range : 0 ≤ sint.Z (W64 ↑j) ∧ sint.Z (W64 ↑j) < 9 := by word
    rw [ite_eq_left range]
    wp_auto
    rw [ite_eq_left range]
    wp_apply readWord a_ptr _ _ range $$ a as a
    rw [ite_eq_left range]
    wp_apply readWord b_ptr _ _ range $$ b as b
    wp_apply wp_sub64
    wp_apply writeWord z_ptr _ _ _ range $$ z as z
    wp_for_post
    iframe
    iexists (j+1)
    rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word,idx,Int.toNat_natCast]
    simp only [minusPrefix]
    iframe
    ipureintro
    word
  · have hj : j = 9 := by word
    subst j
    rw [minus_done a b ha hb]
    wp_end

-- The same bit selects every limb, so the result is a whole operand.
theorem wp_scalar_choose (a b : List w64) (bit : w64)
    (ha : a.length = 9) (hb : b.length = 9) (hbit : bit = 0 ∨ bit = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (Val (array.mk 9 a @!! scalar.ty @!! go!"choose"))
        (Val #(array.mk 9 b))) (Val #bit))
    {{ RET #(array.mk 9 (if bit = 0 then a else b)); True }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (j : Nat),
      "%Hj" ∷ ⌜j ≤ 9⌝ ∗
      "i" ∷ i_ptr ↦ W64 j ∗
      "z" ∷ z_ptr ↦ array.mk 9 (choosePrefix a b bit j)) $$ [i z]
  · iexists 0
    simp only [choosePrefix]
    iframe
    ipureintro
    decide
  wp_for HI
  wp_if_destruct
  · have idx : sint.Z (W64 ↑j) = (j : Int) := by word
    have range : 0 ≤ sint.Z (W64 ↑j) ∧ sint.Z (W64 ↑j) < 9 := by word
    rw [ite_eq_left range]
    wp_apply readWord a_ptr _ _ range $$ a as a
    rw [ite_eq_left range]
    wp_apply readWord b_ptr _ _ range $$ b as b
    wp_apply wp_chooseWord _ _ _ hbit
    rw [ite_eq_left range]
    wp_apply writeWord z_ptr _ _ _ range $$ z as z
    wp_for_post
    iframe
    iexists (j+1)
    rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word,idx,Int.toNat_natCast]
    simp only [choosePrefix]
    iframe
    ipureintro
    word
  · have hj : j = 9 := by word
    subst j
    rw [choose_done a b bit ha hb]
    wp_end

-- We allow a sum below twice the order. This also covers the final
-- reduction in negation when the intermediate difference equals n.
theorem wp_scalar_add (a b : List w64)
    (ha : a.length = 9) (hb : b.length = 9)
    (hs : Limbs.valOf a + Limbs.valOf b < 2*P521.Spec.n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! scalar.ty @!! go!"add")) (Val #(array.mk 9 b)))
    {{ RET #(array.mk 9 (Limbs.scalarAdd a b)); ⌜(Limbs.scalarAdd a b).length = 9 ∧
        Limbs.valOf (Limbs.scalarAdd a b) = (Limbs.valOf a + Limbs.valOf b)%P521.Spec.n⌝ }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (j : Nat),
      "%Hj" ∷ ⌜j ≤ 9⌝ ∗
      "i" ∷ i_ptr ↦ W64 j ∗
      "z" ∷ z_ptr ↦ array.mk 9 (addPrefix a b j).1 ∗
      "c" ∷ c_ptr ↦ (addPrefix a b j).2) $$ [i z c]
  · iexists 0
    simp only [addPrefix]
    iframe
    ipureintro
    decide
  wp_for HI
  wp_if_destruct
  · have idx : sint.Z (W64 ↑j) = (j : Int) := by word
    have range : 0 ≤ sint.Z (W64 ↑j) ∧ sint.Z (W64 ↑j) < 9 := by word
    rw [ite_eq_left range]
    wp_auto
    rw [ite_eq_left range]
    wp_apply readWord a_ptr _ _ range $$ a as a
    rw [ite_eq_left range]
    wp_apply readWord b_ptr _ _ range $$ b as b
    wp_apply wp_add64
    wp_apply writeWord z_ptr _ _ _ range $$ z as z
    wp_for_post
    iframe
    iexists (j+1)
    rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word,idx,Int.toNat_natCast]
    simp only [addPrefix]
    iframe
    ipureintro
    word
  · have hj : j = 9 := by word
    subst j
    rw [add_done a b ha hb]
    -- A borrow from subtracting n selects the original sum.
    wp_apply wp_order
    wp_method_call
    wp_auto
    let z := (Limbs.add a b (W64 0)).1
    have width : z.length = 9 :=
      (Limbs.add_eq a b (W64 0) (by omega) (by decide)).1.trans ha
    have ord : orderWords.arr.length = 9 := rfl
    rw [show orderWords = array.mk 9 orderWords.arr by rfl]
    wp_apply wp_scalar_minus z orderWords.arr width ord
    wp_method_call
    wp_auto
    let d := Limbs.sub z orderWords.arr (W64 0)
    have len : d.1.length = z.length :=
      (Limbs.sub_eq z orderWords.arr (W64 0) (by omega) (by decide)).1
    have bit := sub_bit z orderWords.arr width ord
    wp_apply wp_scalar_choose _ _ _ (by exact len.trans width) (by exact width) (by exact bit)
    rw [← Limbs.choose_eq _ _ _ (by exact len) (by exact bit)]
    have model := Limbs.scalar_add a b ha hb hs
    ispecialize HΦ $$ %model
    simp only [Limbs.scalarAdd,orderWords,z]
    iexact HΦ

theorem wp_scalar_neg (a : List w64) (ha : a.length = 9) (hx : Limbs.valOf a < P521.Spec.n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! scalar.ty @!! go!"neg")) (Val #()))
    {{ RET #(array.mk 9 (Limbs.scalarNeg a)); ⌜(Limbs.scalarNeg a).length = 9 ∧
        Limbs.valOf (Limbs.scalarNeg a) = (P521.Spec.n - Limbs.valOf a)%P521.Spec.n⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_order
  rw [show orderWords = array.mk 9 orderWords.arr by rfl]
  wp_apply wp_scalar_minus orderWords.arr a (by rfl) ha
  wp_method_call
  wp_auto
  rw [show zero_val (GoArray w64 9) = array.mk 9 (List.replicate 9 (W64 0)) by rfl]
  obtain ⟨len,value⟩ := Limbs.from_order a ha hx
  have zero : Limbs.valOf (List.replicate 9 (W64 0)) = 0 := by rfl
  have small : Limbs.valOf (Limbs.sub orderWords.arr a (W64 0)).1 +
      Limbs.valOf (List.replicate 9 (W64 0)) < 2*P521.Spec.n := by
    rw [value,zero]
    omega
  wp_apply wp_scalar_add _ _ (by exact len) (by rfl) (by exact small) as %hr
  ispecialize HΦ $$ %(Limbs.scalar_neg a ha hx)
  simp only [Limbs.scalarNeg,orderWords]
  iexact HΦ

end
end Perennial
