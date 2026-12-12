import PointChoose
import Parameters
import PointAdd

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

-- Only a matching digit underflows when we subtract one.
private theorem hit_eq (d x : w64) (hd : d < 17) (hx : x < 17) :
    ((d ^^^ x) - W64 1) >>> W64 63 = if d = x then 1 else 0 := by
  change ((d ^^^ x) - 1) >>> (63 : w64) = _
  have cases : ∀ a b : Fin 17,
      ((BitVec.ofNat 64 a.val ^^^ BitVec.ofNat 64 b.val) - 1) >>> (63 : w64) =
        if BitVec.ofNat 64 a.val = BitVec.ofNat 64 b.val then 1 else 0 := by
    decide
  have h := cases ⟨d.toNat,hd⟩ ⟨x.toNat,hx⟩
  simpa using h

-- Each iteration reads the old limb before overwriting it in place.
private def update (a b : List w64) (bit : w64) : Nat → List w64
  | 0 => a
  | j+1 =>
    let x := (update a b bit j)[j]?.getD (W64 0)
    let y := b[j]?.getD (W64 0)
    (update a b bit j).set j (if bit = 0 then x else y)

private theorem update_done (a b : List w64) (bit : w64)
    (ha : a.length = 9) (hb : b.length = 9) :
    update a b bit 9 = if bit = 0 then a else b := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,rfl⟩ := nine a ha
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,rfl⟩ := nine b hb
  split <;> rename_i h <;> simp only [update,h,↓reduceIte] <;> rfl

variable [GooseExts]
private def partialEntry (p q : point) (bit : w64) (j : Nat) :=
  point.mk
    (array.mk 9 (update p.x'.arr q.x'.arr bit j))
    (array.mk 9 (update p.y'.arr q.y'.arr bit j))
    (array.mk 9 (update p.z'.arr q.z'.arr bit j))

private theorem all_limbs (p q : point) (bit : w64) (hp : pointWidth p) (hq : pointWidth q) :
    partialEntry p q bit 9 = if bit = 0 then p else q := by
  rw [partialEntry,update_done _ _ _ hp.1 hq.1,update_done _ _ _ hp.2.1 hq.2.1,
    update_done _ _ _ hp.2.2 hq.2.2]
  split <;> rfl

variable [go_gctx : GoGlobalContext] [GooseSemantics] [GooseInterp]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option maxHeartbeats 4000000


def identityPoint := point.mk (zero_val field)
  (array.mk 9 ((List.replicate 9 (zero_val w64)).set 0 (W64 1))) (zero_val field)

-- Both scans update the same three coordinates in their inner loop.
-- Use the surrounding Iris names for the table, entry and destination.
-- Each invocation expands into the proof of its own translated body.
set_option hygiene false in
local macro "scanRow " frac:term : tactic =>
  `(tactic| (
      have idx : sint.Z (W64 ↑i) = (i : Int) := by word
      have range : 0 ≤ sint.Z (W64 ↑i) ∧ sint.Z (W64 ↑i) < 16 := by word
      icases array_acc (V := point) l (sint.Z (W64 ↑i)) _ 16 (array.mk 16 t)
        b range.1 (by rw [idx,Int.toNat_natCast]; exact List.getElem?_eq_getElem inside)
        $$ Hpre with ⟨entry,back⟩
      ihave %hn := typedPointsto_not_null _ _ _ $$ r
      ihave %he := typedPointsto_not_null _ _ _ $$ entry
      iStructNamed entry
      irename x => qx
      irename y => qy
      irename z => qz
      iStructNamed r
      have jr : 0 ≤ sint.Z (W64 ↑j) ∧ sint.Z (W64 ↑j) < 9 := by word
      rw [ite_eq_left jr]
      wp_apply readWord _ _ _ jr $$ x as x
      rw [ite_eq_left range]
      wp_auto
      rw [ite_eq_left jr]
      wp_apply readArrayShare $frac 9 _ _ _ jr $$ qx as qx
      wp_apply wp_chooseWord _ _ _ hbit
      rw [ite_eq_left jr]
      wp_apply writeWord _ _ _ _ jr $$ x as x
      rw [ite_eq_left jr]
      wp_apply readWord _ _ _ jr $$ y as y
      rw [ite_eq_left range]
      wp_auto
      rw [ite_eq_left jr]
      wp_apply readArrayShare $frac 9 _ _ _ jr $$ qy as qy
      wp_apply wp_chooseWord _ _ _ hbit
      rw [ite_eq_left jr]
      wp_apply writeWord _ _ _ _ jr $$ y as y
      rw [ite_eq_left jr]
      wp_apply readWord _ _ _ jr $$ z as z
      rw [ite_eq_left range]
      wp_auto
      rw [ite_eq_left jr]
      wp_apply readArrayShare $frac 9 _ _ _ jr $$ qz as qz
      wp_apply wp_chooseWord _ _ _ hbit
      rw [ite_eq_left jr]
      wp_apply writeWord _ _ _ _ jr $$ z as z
      ihave entry : (arrayIndexRef point (sint.Z (W64 ↑i)) l ↦{$frac} b) $$ [qx qy qz]
      · iapply typedPointsto_combine _ _ _ he
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      ispecialize back $$ entry
      simp only [idx,Int.toNat_natCast,b,List.set_getElem_self]
      wp_for_post
      iframe
      iexists (j+1)
      have ji : sint.Z (W64 ↑j) = (j : Int) := by word
      rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word,ji,Int.toNat_natCast]
      isplit
      · ipureintro
        word
      iframe
      iapply typedPointsto_combine _ _ _ hn
      simp only [TypedPointsto.typedPointstoDef,partialEntry,update]
      iframe
  ))

private def selected (t : List point) (d i : Nat) :=
  if 0 < d ∧ d < i then t[d]?.getD identityPoint else identityPoint

-- At index i, the result contains the selected entry if the scan has
-- reached it, and the identity otherwise. Zero never selects a row.
theorem wp_lookup (l : Loc) (t : List point) (d : w64)
    (ht : t.length = 16) (hw : ∀ p ∈ t, pointWidth p) (hd : d.toNat < 16) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       l ↦ array.mk 16 t }}
      (App (App (Val (@! lookup')) (Val #l)) (Val #d))
    {{ RET #(if d.toNat = 0 then identityPoint else t[d.toNat]?.getD identityPoint);
       l ↦ array.mk 16 t }} := by
  wp_start
  wp_auto
  wp_apply wp_infinity
  ihave HI : (∃ (i : Nat),
      "%Hi" ∷ ⌜1 ≤ i ∧ i ≤ 16⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "r" ∷ r_ptr ↦ selected t d.toNat i) $$ [i r]
  · iexists 1
    rw [show selected t d.toNat 1 = identityPoint by unfold selected; rw [ite_eq_right (by omega)]]
    iframe
    ipureintro
    decide
  wp_for HI
  obtain ⟨pos,hi⟩ := Hi
  wp_if_destruct
  · irename «match» => flag
    have inside : i < t.length := by word
    let a := selected t d.toNat i
    let b := t[i]
    let bit := ((d ^^^ W64 i) - W64 1) >>> W64 63
    have hit : bit = if d.toNat = i then 1 else 0 := by
      unfold bit
      rw [hit_eq d _ (by word) (by word)]
      split <;> split <;> word
    have hbit : bit = 0 ∨ bit = 1 := by rw [hit]; split <;> simp
    ihave HJ : (∃ (j : Nat),
        "%Hj" ∷ ⌜j ≤ 9⌝ ∗
        "j" ∷ j_ptr ↦ W64 j ∗
        "r" ∷ r_ptr ↦ partialEntry a b bit j) $$ [j r]
    · iexists 0
      rw [show partialEntry a b bit 0 = selected t d.toNat i by rfl]
      iframe
      ipureintro
      decide
    wp_for HJ
    wp_if_destruct
    · scanRow (DFrac.own 1)
    · have done : j = 9 := by word
      subst j
      have ha : pointWidth a := by
        unfold a selected
        split
        · rw [List.getElem?_eq_getElem (by omega : d.toNat < t.length),Option.getD_some]
          exact hw _ (List.getElem_mem _)
        · exact ⟨rfl,rfl,rfl⟩
      rw [all_limbs a b bit ha (hw _ (List.getElem_mem _))]
      have next : (if bit = 0 then a else b) = selected t d.toNat (i+1) := by
        rw [hit]
        by_cases hd' : d.toNat = i
        · simp [hd',selected,show 0 < i by omega,b,List.getElem?_eq_getElem inside]
        · simp only [hd',↓reduceIte,a,selected]
          split <;> split <;> first | rfl | omega
      rw [next]
      wp_for_post
      iframe
      iexists (i+1)
      rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
      iframe
      ipureintro
      word
  · have done : i = 16 := by word
    subst i
    rw [show selected t d.toNat 16 =
        (if d.toNat = 0 then identityPoint else t[d.toNat]?.getD identityPoint) by
      unfold selected
      split <;> split <;> first | rfl | omega]
    iapply HΦ
    iexact Hpre

set_option exponentiation.threshold 2048

def baseSelected (t : List point) (d i : Nat) :=
  if 0 < d ∧ d ≤ i then t[d-1]?.getD identityPoint else identityPoint

-- Magnitude d selects slot d-1 here. After the scan the final loop
-- conditionally negates Y, leaving X and Z untouched.
theorem wp_lookupBase (dq : DFrac) (l : Loc) (t : List point) (d sign : w64)
    (ht : t.length = 16) (hw : ∀ p ∈ t, pointWidth p ∧ Limbs.valOf p.y'.arr < P521.p)
    (hd : d.toNat ≤ 16) (hs : sign = 0 ∨ sign = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       l ↦{dq} array.mk 16 t }}
      (App (App (App (Val (@! lookupBase)) (Val #l)) (Val #d)) (Val #sign))
    {{ (r : point), RET #r; l ↦{dq} array.mk 16 t ∗
        ⌜let a := baseSelected t d.toNat 16;
          r.x' = a.x' ∧ r.z' = a.z' ∧ Encodes r.y'
            (if sign = 0 then Limbs.valOf a.y'.arr else (P521.p-Limbs.valOf a.y'.arr)%P521.p)⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_infinity
  ihave HI : (∃ (i : Nat),
      "%Hi" ∷ ⌜i ≤ 16⌝ ∗
      "i" ∷ i_ptr ↦ W64 i ∗
      "r" ∷ r_ptr ↦ baseSelected t d.toNat i) $$ [i r]
  · iexists 0
    rw [show baseSelected t d.toNat 0 = identityPoint by
      unfold baseSelected
      rw [ite_eq_right (by omega)]]
    iframe
    ipureintro
    decide
  wp_for HI
  wp_if_destruct
  · irename «match» => flag
    have inside : i < t.length := by word
    let a := baseSelected t d.toNat i
    let b := t[i]
    let bit := ((d ^^^ (W64 i + W64 1)) - W64 1) >>> W64 63
    have hit : bit = if d.toNat = i+1 then 1 else 0 := by
      unfold bit
      rw [hit_eq d _ (by word) (by word)]
      split <;> split <;> word
    have hbit : bit = 0 ∨ bit = 1 := by rw [hit]; split <;> simp
    ihave HJ : (∃ (j : Nat),
        "%Hj" ∷ ⌜j ≤ 9⌝ ∗
        "j" ∷ j_ptr ↦ W64 j ∗
        "r" ∷ r_ptr ↦ partialEntry a b bit j) $$ [j r]
    · iexists 0
      rw [show partialEntry a b bit 0 = baseSelected t d.toNat i by rfl]
      iframe
      ipureintro
      decide
    wp_for HJ
    wp_if_destruct
    · scanRow dq
    · have done : j = 9 := by word
      subst j
      have ha : pointWidth a := by
        unfold a baseSelected
        split
        · rw [List.getElem?_eq_getElem (by omega : d.toNat-1 < t.length),Option.getD_some]
          exact (hw _ (List.getElem_mem _)).1
        · exact ⟨rfl,rfl,rfl⟩
      rw [all_limbs a b bit ha (hw _ (List.getElem_mem _)).1]
      have next : (if bit = 0 then a else b) = baseSelected t d.toNat (i+1) := by
        rw [hit]
        by_cases hd' : d.toNat = i+1
        · simp [hd',baseSelected,b,List.getElem?_eq_getElem inside]
        · simp only [hd',↓reduceIte,a,baseSelected]
          split <;> split <;> first | rfl | omega
      rw [next]
      wp_for_post
      iframe
      iexists (i+1)
      rw [show W64 (i : Int) + W64 1 = W64 ((i+1 : Nat) : Int) by word]
      iframe
      ipureintro
      word
  · have done : i = 16 := by word
    subst i
    -- The sign bit selects the additive inverse even when d is zero.
    -- Both signs of the identity still represent infinity.
    let a := baseSelected t d.toNat 16
    have ha : pointWidth a ∧ Limbs.valOf a.y'.arr < P521.p := by
      unfold a baseSelected
      split
      · rw [List.getElem?_eq_getElem (by omega : d.toNat-1 < t.length),Option.getD_some]
        exact hw _ (List.getElem_mem _)
      · exact ⟨⟨rfl,rfl,rfl⟩,by exact (by decide : 1 < P521.p)⟩
    have hy : Encodes a.y' (Limbs.valOf a.y'.arr) := ⟨ha.1.2.1,ha.2,rfl⟩
    have hz : Encodes (zero_val field) 0 := ⟨rfl,by exact (by decide : 0 < P521.p),rfl⟩
    wp_apply wp_sub_encodes hz hy as %ny %hn
    ihave HS : (∃ (j : Nat),
        "%Hj" ∷ ⌜j ≤ 9⌝ ∗
        "j" ∷ j_ptr ↦ W64 j ∗
        "r" ∷ r_ptr ↦ point.mk a.x' (array.mk 9 (update a.y'.arr ny.arr sign j)) a.z') $$ [j r]
    · iexists 0
      simp only [update]
      iframe
      ipureintro
      decide
    wp_for HS
    wp_if_destruct
    · ihave %hr := typedPointsto_not_null _ _ _ $$ r
      iStructNamed r
      have jr : 0 ≤ sint.Z (W64 ↑j) ∧ sint.Z (W64 ↑j) < 9 := by word
      rw [ite_eq_left jr]
      wp_apply readWord _ _ _ jr $$ y as y
      rw [ite_eq_left jr]
      wp_apply readWord _ _ _ jr $$ neg as neg
      wp_apply wp_chooseWord _ _ _ hs
      rw [ite_eq_left jr]
      wp_apply writeWord _ _ _ _ jr $$ y as y
      wp_for_post
      iframe
      iexists (j+1)
      have ji : sint.Z (W64 ↑j) = (j : Int) := by word
      rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word,ji,Int.toNat_natCast]
      isplit
      · ipureintro
        word
      iframe
      iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef,update]
      iframe
    · have done : j = 9 := by word
      subst j
      rw [update_done _ _ _ hy.len hn.len]
      iapply HΦ
      iframe
      ipureintro
      refine ⟨rfl,rfl,?_⟩
      by_cases h : sign = 0
      · simp only [h,↓reduceIte]
        exact hy
      · simp only [h,↓reduceIte]
        exact hn

-- A row contains the first sixteen positive multiples of its base.
def baseRow (t : List point) (a : P521.Spec.Triple) :=
  t.length = 16 ∧ ∀ i, i < 16 →
    PointEncodes (t[i]?.getD identityPoint) (a.row (i+1))

theorem wp_signed_row (dq : DFrac) (l : Loc) (t : List point) (a : P521.Spec.Triple)
    (d sign : w64) (ht : baseRow t a)
    (hd : d.toNat ≤ 16) (hs : sign = 0 ∨ sign = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       l ↦{dq} array.mk 16 t }}
      (App (App (App (Val (@! lookupBase)) (Val #l)) (Val #d)) (Val #sign))
    {{ (r : point), RET #r; l ↦{dq} array.mk 16 t ∗
        ⌜PointEncodes r (a.signedRow d.toNat sign.toNat)⌝ }} := by
  have widths : ∀ q ∈ t, pointWidth q ∧ Limbs.valOf q.y'.arr < P521.p := by
    intro q h
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
    have e := ht.2 i (by rw [← ht.1]; exact hi)
    rw [List.getElem?_eq_getElem hi,Option.getD_some] at e
    exact ⟨⟨e.1.len,e.2.1.len,e.2.2.len⟩,e.2.1.small⟩
  have row : PointEncodes (baseSelected t d.toNat 16) (a.row d.toNat) := by
    unfold baseSelected
    split
    · have h := ht.2 (d.toNat-1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ d.toNat)] at h
    · rw [show d.toNat = 0 by omega,P521.Spec.Triple.row]
      exact ⟨⟨rfl,by exact (by decide : 0 < P521.p),rfl⟩,
        ⟨rfl,by exact (by decide : 1 < P521.p),rfl⟩,
        ⟨rfl,by exact (by decide : 0 < P521.p),rfl⟩⟩
  wp_start_folded
  ihave pre : (isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      l ↦{dq} array.mk 16 t) $$ [Hpre]
  · iframe
    iexact Hpkg
  wp_apply wp_lookupBase dq l t d sign ht.1 widths hd hs $$ pre as %r ⟨table,%out⟩
  iapply HΦ
  iframe
  ipureintro
  obtain ⟨x,z,y⟩ := out
  rw [P521.Spec.Triple.signedRow]
  have small := row.2.1.small
  rw [row.2.1.eq] at small
  rw [row.2.1.eq] at y
  rcases hs with rfl | rfl
  · simp only [↓reduceIte] at y
    exact ⟨x ▸ row.1,y,z ▸ row.2.2⟩
  · simp only [show (1 : w64) ≠ 0 by decide,↓reduceIte] at y
    rw [← Nat.mod_eq_of_lt small] at y
    exact ⟨x ▸ row.1,y,z ▸ row.2.2⟩

end
end Perennial
