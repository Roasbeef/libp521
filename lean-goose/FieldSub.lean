import FieldAdd

namespace Perennial.Limbs

-- Subtraction complements eight full words and nine bits of the last.
def complement (ys : List w64) :=
  (ys.take 8).map (fun y => ~~~y) ++ [(ys[8]?.getD (W64 0)) ^^^ W64 511]

private theorem flip_top (x : w64) (hx : x.toNat ≤ 511) :
    (x ^^^ W64 511).toNat + x.toNat = 511 := by
  have small : ∀ i : Fin 512,
      (BitVec.ofNat 64 i.val ^^^ W64 511).toNat + i.val = 511 := by decide +kernel
  simpa using small ⟨x.toNat,by omega⟩

theorem complement_eq (ys : List w64) (len : ys.length = 9) (h : valOf ys < P521.p) :
    (complement ys).length = 9 ∧ valOf (complement ys) = P521.p - valOf ys := by
  have top := top_word ys len (by omega)
  obtain ⟨a,b,c,d,e,f,g,i,j,rfl⟩ := nine ys len
  have hj := flip_top j top
  refine ⟨rfl,?_⟩
  change valOf [~~~a,~~~b,~~~c,~~~d,~~~e,~~~f,~~~g,~~~i,j ^^^ W64 511] = _
  simp only [valOf,List.map_cons,List.map_nil,P521.value,P521.W,
    P521.p,P521.B,BitVec.toNat_not]
  omega

end Perennial.Limbs

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem wp_field_subTo (z x y : Loc) (dq : DFrac) (R : IProp GF) (a b : List w64)
    (ha : a.length = 9) (hb : b.length = 9)
    (hx : Limbs.valOf a < P521.p) (hy : Limbs.valOf b < P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       x ↦{dq} array.mk 9 a ∗ y ↦{dq} array.mk 9 b ∗
       (x ↦{dq} array.mk 9 a -∗ y ↦{dq} array.mk 9 b -∗
         ∃ (old : GoArray w64 9), z ↦ old ∗ R) }}
      (App (App (Val (z @!! go.GoType.PointerType field.ty @!! go!"subTo")) (Val #x)) (Val #y))
    {{ RET #(); ∃ (r : GoArray w64 9), z ↦ r ∗ R ∗ ⌜r.arr.length = 9 ∧
        decodeWords r = (Limbs.valOf a + P521.p - Limbs.valOf b)%P521.p⌝ }} := by
  wp_start as ⟨X,Y,restore⟩
  wp_auto
  iterate 9
    wp_apply readArrayShare dq 9 x _ _ (by decide) $$ X as X
    wp_apply readArrayShare dq 9 y _ _ (by decide) $$ Y as Y
    wp_apply wp_add64
  have top := Limbs.flip_top _ (top_word b hb (by omega))
  wp_apply wp_correction _ (top_sum _ _ _ _ _ (top_word a ha (by omega)) (by omega))
  iterate 9
    wp_apply wp_sub64
  icases restore $$ X Y with ⟨%old,Z,rest⟩
  wp_auto
  iapply HΦ
  iexists _
  iframe
  ipureintro
  obtain ⟨len,eq⟩ := Limbs.complement_eq b hb hy
  have result := Limbs.field_add a (Limbs.complement b) ha len hx (by omega)
  rw [eq,← Nat.add_sub_assoc (Nat.le_of_lt hy)] at result
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,rfl⟩ := nine a ha
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,rfl⟩ := nine b hb
  exact result

theorem wp_field_sub (a b : List w64)
    (ha : a.length = 9) (hb : b.length = 9)
    (hx : Limbs.valOf a < P521.p) (hy : Limbs.valOf b < P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! field.ty @!! go!"sub")) (Val #(array.mk 9 b)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = (Limbs.valOf a + P521.p - Limbs.valOf b)%P521.p⌝ }} := by
  wp_start
  wp_auto

  wp_apply wp_field_subTo _ _ _ (DFrac.own 1) iprop(True) a b ha hb hx hy
    $$ [$Hpkg $x $y z] as ⟨%r,z,-,%hr⟩
  · iintro _ _
    iexists _
    iframe
  iapply HΦ
  ipureintro
  exact hr

end
end Perennial
