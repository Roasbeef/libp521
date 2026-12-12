import Lookup

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521

set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000

open Spec.Triple

variable [GooseExts]

def built (ts : List (GoArray point 16)) (i : Nat) :=
  ts.length = 105 ∧ ∀ j, j < i →
    baseRow (ts[j]?.getD (zero_val (GoArray point 16))).arr (generatorPower j)

private def filled (t : List point) (a : Spec.Triple) (n : Nat) :=
  t.length = 16 ∧ ∀ i, i < n →
    PointEncodes (t[i]?.getD identityPoint) (a.row (i+1))

private theorem fill {t : List point} {a : Spec.Triple} {n : Nat} {q : point}
    (h : filled t a n) (hn : n < 16) (hq : PointEncodes q (a.row (n+1))) :
    filled (t.set n q) a (n+1) := by
  obtain ⟨len,prev⟩ := h
  refine ⟨by simpa,?_⟩
  intro j hj
  by_cases e : n = j
  · subst j
    simpa [List.getElem?_set,len,hn] using hq
  · simpa [List.getElem?_set,e] using prev j (by omega)

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_buildRows :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! buildRows)) (Val #()))
    {{ (l : Loc), RET #l; ∃ (ts : List (GoArray point 16)), l ↦ array.mk 105 ts ∗
        ⌜built ts 105⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_basePoint
  irename «$r0» => allRows

  -- All preceding rows encode the expected multiples of their bases.
  ihave HI : (∃ (i : Nat) (ts : List (GoArray point 16)) (q : point),
      "%Hi" ∷ ⌜i ≤ 105 ∧ built ts i ∧ PointEncodes q (generatorPower i)⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "allRows" ∷ «$r0_ptr» ↦ array.mk 105 ts ∗
      "p" ∷ p_ptr ↦ q) $$ [i allRows p]
  · iexists 0, (List.replicate 105 (zero_val (GoArray point 16))),
      (point.mk gxWords gyWords (array.mk 9 ((List.replicate 9 (zero_val w64)).set 0 (W64 1))))
    rw [show zero_val (GoArray (GoArray point 16) 105) =
        array.mk 105 (List.replicate 105 (zero_val (GoArray point 16))) by rfl]
    iframe
    ipureintro
    exact ⟨by decide,⟨by simp,fun j hj => by omega⟩,
      ⟨rfl,by exact (by decide : decodeWords gxWords < P521.p),parameter_values.2.2.1⟩,
      ⟨rfl,by exact (by decide : decodeWords gyWords < P521.p),parameter_values.2.2.2.1⟩,
      ⟨rfl,by exact (by decide : 1 < P521.p),rfl⟩⟩
  wp_for HI
  obtain ⟨hi,ht,hq⟩ := Hi
  wp_if_destruct
  · have idx : sint.Z (W64 ↑i) = (i : Int) := by word
    have inside : i < ts.length := by rw [ht.1]; word
    rw [idx,ite_eq_left (by word)]
    icases array_acc (V := GoArray point 16) «$r0_ptr» (i : Int) _ 105 (array.mk 105 ts)
      ts[i] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem inside)
      $$ allRows with ⟨row,outer⟩
    ihave %hlen := array_len _ _ _ _ $$ row
    wp_auto
    let loc := arrayIndexRef (GoArray point 16) (i : Int) «$r0_ptr»
    let init := ts[i].arr
    have len : init.length = 16 := by unfold init; omega
    rw [show sint.Z (W64 0) = 0 by rfl]
    icases array_acc (V := point) loc 0 _ 16 (array.mk 16 init)
      init[0] (by decide) (by rw [Int.toNat_zero]; exact List.getElem?_eq_getElem (show 0 < init.length by omega))
      $$ row with ⟨slot,back⟩
    wp_auto
    ispecialize back $$ slot

    -- Slot zero holds the base. Each pass fills two more slots.
    ihave HJ : (∃ (j : Nat) (t : List point),
        "%Hj" ∷ ⌜1 ≤ j ∧ j ≤ 8 ∧ filled t (generatorPower i) (2*j-1)⌝ ∗
        "j" ∷ j_ptr ↦ W64 j ∗
        "row" ∷ loc ↦ array.mk 16 t) $$ [j back]
    · iexists 1, init.set 0 q
      iframe
      ipureintro
      refine ⟨by decide,by decide,by simpa,?_⟩
      intro n hn
      rw [show n = 0 by omega,List.getElem?_set,ite_eq_left (by decide)]
      simp only [len,show 0 < 16 by decide,↓reduceIte,Option.getD_some]
      rw [Spec.Triple.row]
      exact hq
    wp_for HJ
    obtain ⟨pos,hj,htab⟩ := Hj
    wp_if_destruct
    · rw [idx,ite_eq_left (by word)]
      wp_auto
      have prev : sint.Z (W64 ↑j - W64 1) = ((j-1 : Nat) : Int) := by word
      have live : j-1 < t.length := by rw [htab.1]; omega
      rw [prev,ite_eq_left (by omega)]
      icases array_acc (V := point) loc ((j-1 : Nat) : Int) _ 16 (array.mk 16 t)
        t[j-1] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem live)
        $$ row with ⟨slot,back⟩
      wp_auto
      wp_method_call
      wp_auto
      ispecialize back $$ slot
      simp only [Int.toNat_natCast,List.set_getElem_self]
      have hp := htab.2 (j-1) (by omega)
      rw [List.getElem?_eq_getElem live,Option.getD_some,Nat.sub_add_cancel pos] at hp
      wp_apply wp_point_double _ _ hp as %u %hu
      rw [idx,ite_eq_left (by word)]
      wp_auto
      have even : sint.Z (W64 2 * W64 ↑j - W64 1) = ((2*j-1 : Nat) : Int) := by word
      have inE : 2*j-1 < t.length := by rw [htab.1]; word
      rw [even,ite_eq_left (by word)]
      icases array_acc (V := point) loc ((2*j-1 : Nat) : Int) _ 16 (array.mk 16 t)
        t[2*j-1] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem inE)
        $$ back with ⟨slot,back⟩
      wp_auto
      rw [idx,ite_eq_left (by word)]
      wp_auto
      rw [even,ite_eq_left (by word)]
      wp_auto
      wp_method_call
      wp_auto
      wp_apply wp_point_add _ _ _ _ hu hq as %v %hv
      ispecialize back $$ slot
      simp only [Int.toNat_natCast]
      rw [idx,ite_eq_left (by word)]
      wp_auto
      have odd : sint.Z (W64 2 * W64 ↑j) = ((2*j : Nat) : Int) := by word
      rw [odd,ite_eq_left (by word)]
      let t' := t.set (2*j-1) u
      have inO : 2*j < t'.length := by unfold t'; rw [List.length_set,htab.1]; word
      icases array_acc (V := point) loc ((2*j : Nat) : Int) _ 16 (array.mk 16 t')
        t'[2*j] (by omega) (by rw [Int.toNat_natCast]; exact List.getElem?_eq_getElem inO)
        $$ back with ⟨slot,back⟩
      wp_auto
      ispecialize back $$ slot
      simp only [Int.toNat_natCast]
      wp_for_post
      iframe
      iexists (j+1), t'.set (2*j) v
      rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word]
      iframe
      ipureintro
      refine ⟨by omega,by word,?_⟩
      rw [show 2*(j+1)-1 = 2*j+1 by omega]
      let a := generatorPower i
      have e : a.row (2*j-1+1) = (a.row j).twice := by
        rw [Nat.sub_add_cancel (by omega),Spec.Triple.row,ite_eq_right (by omega),ite_eq_right (by omega)]
        simp
      have o : a.row (2*j+1) = (a.row j).twice.sum a := by
        rw [Spec.Triple.row,ite_eq_right (by omega),ite_eq_right (by omega)]
        simp [show (2*j+1)/2 = j by omega,show (2*j+1)%2 = 1 by omega]
      have more := fill htab (by word) (show PointEncodes u _ by rw [e]; exact hu)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*j)] at more
      exact fill more (by word) (by rw [o]; exact hv)
    · -- The last slot is twice slot seven. Double it again for the next row.
      have done : j = 8 := by word
      subst j
      rw [idx,ite_eq_left (by word)]
      wp_auto
      have in7 : 7 < t.length := by rw [htab.1]; decide
      have in15 : 15 < t.length := by rw [htab.1]; decide
      rw [show sint.Z (W64 7) = 7 by rfl]
      icases array_acc (V := point) loc 7 _ 16 (array.mk 16 t)
        t[7] (by decide) (List.getElem?_eq_getElem in7) $$ row with ⟨slot,back⟩
      wp_method_call
      wp_auto
      ispecialize back $$ slot
      simp only [show (7 : Int).toNat = 7 by rfl,List.set_getElem_self]
      have h8 := htab.2 7 (by decide)
      rw [List.getElem?_eq_getElem in7,Option.getD_some] at h8
      wp_apply wp_point_double _ _ h8 as %u %hu
      rw [idx,ite_eq_left (by word)]
      wp_auto
      rw [show sint.Z (W64 15) = 15 by rfl]
      icases array_acc (V := point) loc 15 _ 16 (array.mk 16 t)
        t[15] (by decide) (List.getElem?_eq_getElem in15) $$ back with ⟨slot,back⟩
      wp_auto
      rw [idx,ite_eq_left (by word)]
      wp_auto
      rw [show sint.Z (W64 15) = 15 by rfl]
      wp_method_call
      wp_auto
      have h16 : PointEncodes u ((generatorPower i).row 16) := by
        rw [Spec.Triple.row]
        exact hu
      wp_apply wp_point_double _ _ h16 as %v %hv
      ispecialize back $$ slot
      ispecialize outer $$ back
      simp only [Int.toNat_natCast]
      wp_for_post
      iframe
      let final := array.mk 16 (t.set 15 u)
      iexists (i+1),ts.set i final,v
      rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
      iframe
      ipureintro
      refine ⟨by word,⟨by simpa using ht.1,?_⟩,hv⟩
      intro j hj
      by_cases e : i = j
      · subst j
        rw [List.getElem?_set,ite_eq_left rfl,ite_eq_left inside,Option.getD_some]
        exact fill htab (by decide) h16
      · simpa [List.getElem?_set,e] using ht.2 j (by omega)
  · have done : i = 105 := by word
    subst i
    iapply HΦ
    iexists ts
    iframe
    ipureintro
    exact ht

end
end Perennial
