import LimbAdd
import ScalarBit

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

-- A canonical operand, or p itself, has at most nine bits in limb eight.
theorem top_word (xs : List w64) (len : xs.length = 9)
    (h : Limbs.valOf xs ≤ P521.p) :
    (xs[8]?.getD (W64 0)).toNat ≤ 511 := by
  have hi : 8 < xs.length := by omega
  have hh := limb_at xs 8 _ (List.getElem?_eq_getElem hi)
  rw [List.getElem?_eq_getElem hi,Option.getD_some,← hh]
  unfold Limbs.valOf P521.p P521.B at *
  omega

theorem top_sum (x y a b c : w64) (hx : x.toNat ≤ 511)
    (hy : y.toNat ≤ 511) : (x+y+carry64 a b c).toNat < 1024 := by
  have bit (w : w64) : (w >>> W64 63).toNat ≤ 1 := by
    rw [BitVec.ushiftRight_eq',BitVec.toNat_ushiftRight,
        show (W64 63).toNat = 63 by decide,Nat.shiftRight_eq_div_pow]
    have := w.isLt
    omega
  have hc : (carry64 a b c).toNat ≤ 1 := bit _
  simp only [BitVec.toNat_add]
  omega

theorem nine (xs : List w64) (h : xs.length = 9) :
    ∃ a b c d e f g i j, xs = [a,b,c,d,e,f,g,i,j] := by
  iterate 9
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_length_pos (l := xs)
      (by (try simp only [List.length_cons] at h); omega)
  simp_all

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

-- Both helpers recover the length from ownership. This keeps the
-- index proof independent of the values stored by earlier steps.
omit package_sem in
theorem readArrayShare (dq : DFrac) (n : Nat) (l : Loc) (i : Int) (xs : List w64) (hi : 0 ≤ i ∧ i < n) :
    {{ (typedPointsto l (array.mk n xs) dq : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.uint64))) (Val #(arrayIndexRef w64 i l)))
    {{ RET #(xs[i.toNat]?.getD (W64 0)); l ↦{dq} array.mk n xs }} := by
  wp_start as H
  ihave %hlen := array_len _ _ _ _ $$ H
  have h : i.toNat < xs.length := by omega
  icases array_acc (V := w64) l i _ n (array.mk n xs) xs[i.toNat] hi.1
    (List.getElem?_eq_getElem h) $$ H with ⟨Hw,Hr⟩
  wp_apply IntoValTyped.wp_load (t := go.uint64) _ _ _ $$ Hw as Hw
  ispecialize Hr $$ Hw
  simp only [List.getElem?_eq_getElem h,Option.getD_some,List.set_getElem_self]
  iapply HΦ
  iexact Hr

omit package_sem in
abbrev readArrayWord := @readArrayShare _ _ _ _ hlc GF _ _ (DFrac.own 1)

omit package_sem in
abbrev readWord := @readArrayWord _ _ _ _ hlc GF _ _ 9

omit package_sem in
theorem writeArrayWord (n : Nat) (l : Loc) (i : Int) (xs : List w64) (v : w64) (hi : 0 ≤ i ∧ i < n) :
    {{ (typedPointsto l (array.mk n xs) (DFrac.own 1) : IProp GF) }}
      (App (Val (GoInstruction (GoStore go.uint64))) (Val (PairV #(arrayIndexRef w64 i l) #v)))
    {{ RET #(); l ↦ array.mk n (xs.set i.toNat v) }} := by
  wp_start as H
  ihave %hlen := array_len _ _ _ _ $$ H
  have h : i.toNat < xs.length := by omega
  icases array_acc (V := w64) l i _ n (array.mk n xs) xs[i.toNat] hi.1
    (List.getElem?_eq_getElem h) $$ H with ⟨Hw,Hr⟩
  wp_apply IntoValTyped.wp_store (t := go.uint64) _ _ _ $$ Hw as Hw
  iapply HΦ
  iapply Hr $$ Hw

omit package_sem in
abbrev writeWord := @writeArrayWord _ _ _ _ hlc GF _ _ 9

-- We only need read shares until the final store. Returning the shares
-- restores the destination and any inputs the caller wants to keep.
theorem wp_field_addTo (z x y : Loc) (dq : DFrac) (R : IProp GF) (a b : List w64)
    (ha : a.length = 9) (hb : b.length = 9)
    (hx : Limbs.valOf a < P521.p) (hy : Limbs.valOf b ≤ P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       x ↦{dq} array.mk 9 a ∗ y ↦{dq} array.mk 9 b ∗
       (x ↦{dq} array.mk 9 a -∗ y ↦{dq} array.mk 9 b -∗
         ∃ (old : GoArray w64 9), z ↦ old ∗ R) }}
      (App (App (Val (z @!! go.GoType.PointerType field.ty @!! go!"addTo")) (Val #x)) (Val #y))
    {{ RET #(); ∃ (r : GoArray w64 9), z ↦ r ∗ R ∗ ⌜r.arr.length = 9 ∧
        decodeWords r = (Limbs.valOf a + Limbs.valOf b)%P521.p⌝ }} := by
  wp_start as ⟨X,Y,restore⟩
  wp_auto
  iterate 9
    wp_apply readArrayShare dq 9 x _ _ (by decide) $$ X as X
    wp_apply readArrayShare dq 9 y _ _ (by decide) $$ Y as Y
    wp_apply wp_add64
  wp_apply wp_correction _ (top_sum _ _ _ _ _ (top_word a ha (by omega)) (top_word b hb hy))
  iterate 9
    wp_apply wp_sub64
  icases restore $$ X Y with ⟨%old,Z,rest⟩
  wp_auto
  iapply HΦ
  iexists _
  iframe
  ipureintro
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,rfl⟩ := nine a ha
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,rfl⟩ := nine b hb
  exact Limbs.field_add _ _ ha hb hx hy

theorem wp_field_add (a b : List w64)
    (ha : a.length = 9) (hb : b.length = 9)
    (hx : Limbs.valOf a < P521.p) (hy : Limbs.valOf b ≤ P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! field.ty @!! go!"add")) (Val #(array.mk 9 b)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = (Limbs.valOf a + Limbs.valOf b)%P521.p⌝ }} := by
  wp_start
  wp_auto

  wp_apply wp_field_addTo _ _ _ (DFrac.own 1) iprop(True) a b ha hb hx hy
    $$ [$Hpkg $x $y z] as ⟨%r,z,-,%hr⟩
  · iintro _ _
    iexists _
    iframe
  iapply HΦ
  ipureintro
  exact hr

end
end Perennial
