import Inverse
import PointOps

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 Limbs

set_option exponentiation.threshold 2048

-- Preserve both the value and the preconditions for the next operation.
structure Encodes (a : GoArray w64 9) (x : Nat) : Prop where
  len : a.arr.length = 9
  small : valOf a.arr < p
  eq : valOf a.arr = x

theorem Encodes.mod (a : GoArray w64 9) (x : Nat)
    (h : a.arr.length = 9 ∧ decodeWords a = x%p) : Encodes a (x%p) :=
  ⟨h.1,show decodeWords a < p from h.2 ▸ Nat.mod_lt _ (by decide),h.2⟩

theorem b_encodes : Encodes bWords Spec.coeffB := by
  have h := parameter_values.2.2.2.2
  exact ⟨rfl,show decodeWords bWords < p from h ▸ (by decide : Spec.coeffB < p),h⟩

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_mul_encodes {a b : GoArray w64 9} {x y : Nat}
    (ha : Encodes a x) (hb : Encodes b y) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! field.ty @!! go!"mul")) (Val #b))
    {{ (r : GoArray w64 9), RET #r; ⌜Encodes r ((x*y)%p)⌝ }} := by
  wp_start_folded
  wp_apply wp_field_mul a.arr b.arr ha.len hb.len ha.small hb.small as %r %hr
  iapply HΦ
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_add_encodes {a b : GoArray w64 9} {x y : Nat}
    (ha : Encodes a x) (hb : Encodes b y) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! field.ty @!! go!"add")) (Val #b))
    {{ (r : GoArray w64 9), RET #r; ⌜Encodes r ((x+y)%p)⌝ }} := by
  wp_start_folded
  wp_apply wp_field_add a.arr b.arr ha.len hb.len ha.small (Nat.le_of_lt hb.small) as %r %hr
  iapply HΦ
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_sub_encodes {a b : GoArray w64 9} {x y : Nat}
    (ha : Encodes a x) (hb : Encodes b y) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! field.ty @!! go!"sub")) (Val #b))
    {{ (r : GoArray w64 9), RET #r; ⌜Encodes r ((x+p-y)%p)⌝ }} := by
  wp_start_folded
  wp_apply wp_field_sub a.arr b.arr ha.len hb.len ha.small hb.small as %r %hr
  iapply HΦ
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_triple_encodes {a : GoArray w64 9} {x : Nat} (ha : Encodes a x) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! field.ty @!! go!"triple")) (Val #()))
    {{ (r : GoArray w64 9), RET #r; ⌜Encodes r ((3*x)%p)⌝ }} := by
  wp_start_folded
  wp_apply wp_field_triple a.arr ha.len ha.small as %r %hr
  iapply HΦ
  ipureintro
  rw [ha.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_square_encodes {a : GoArray w64 9} {x : Nat} (ha : Encodes a x) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! field.ty @!! go!"square")) (Val #()))
    {{ (r : GoArray w64 9), RET #r; ⌜Encodes r ((x*x)%p)⌝ }} := by
  wp_start_folded
  wp_apply wp_field_square a.arr ha.len ha.small as %r %hr
  iapply HΦ
  ipureintro
  rw [ha.eq] at hr
  exact Encodes.mod _ _ hr

-- The point formulas reuse temporaries. Each rule gives back the inputs
-- that the call did not overwrite.
theorem wp_mulTo_encodes (z x y : Loc) (old : GoArray w64 9)
    {a b : GoArray w64 9} {u v : Nat} (ha : Encodes a u) (hb : Encodes b v) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       z ↦ old ∗ x ↦ a ∗ y ↦ b }}
      (App (App (Val (z @!! go.GoType.PointerType field.ty @!! go!"mulTo")) (Val #x)) (Val #y))
    {{ RET #(); ∃ (r : GoArray w64 9), z ↦ r ∗ x ↦ a ∗ y ↦ b ∗ ⌜Encodes r ((u*v)%p)⌝ }} := by
  wp_start_folded as ⟨Z,X,Y⟩
  wp_apply wp_field_mulTo z x y old a.arr b.arr ha.len hb.len ha.small hb.small
    $$ [$Hpkg $Z $X $Y] as ⟨%r,Z,X,Y,%hr⟩
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_squareTo_encodes (z x : Loc) (old : GoArray w64 9)
    {a : GoArray w64 9} {u : Nat} (ha : Encodes a u) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       z ↦ old ∗ x ↦ a }}
      (App (Val (z @!! go.GoType.PointerType field.ty @!! go!"squareTo")) (Val #x))
    {{ RET #(); ∃ (r : GoArray w64 9), z ↦ r ∗ x ↦ a ∗ ⌜Encodes r ((u*u)%p)⌝ }} := by
  wp_start_folded as ⟨Z,X⟩
  wp_apply wp_field_squareTo z x old a.arr ha.len ha.small
    $$ [$Hpkg $Z $X] as ⟨%r,Z,X,%hr⟩
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [ha.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_addTo_encodes (z x y : Loc) (old : GoArray w64 9)
    {a b : GoArray w64 9} {u v : Nat} (ha : Encodes a u) (hb : Encodes b v) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       z ↦ old ∗ x ↦ a ∗ y ↦ b }}
      (App (App (Val (z @!! go.GoType.PointerType field.ty @!! go!"addTo")) (Val #x)) (Val #y))
    {{ RET #(); ∃ (r : GoArray w64 9), z ↦ r ∗ x ↦ a ∗ y ↦ b ∗ ⌜Encodes r ((u+v)%p)⌝ }} := by
  wp_start_folded as ⟨Z,X,Y⟩
  wp_apply wp_field_addTo z x y (DFrac.own 1) iprop(x ↦ a ∗ y ↦ b)
    a.arr b.arr ha.len hb.len ha.small (Nat.le_of_lt hb.small)
    $$ [$Hpkg $X $Y Z] as ⟨%r,Z,⟨X,Y⟩,%hr⟩
  · iintro X Y
    iexists old
    iframe
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_subTo_encodes (z x y : Loc) (old : GoArray w64 9)
    {a b : GoArray w64 9} {u v : Nat} (ha : Encodes a u) (hb : Encodes b v) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       z ↦ old ∗ x ↦ a ∗ y ↦ b }}
      (App (App (Val (z @!! go.GoType.PointerType field.ty @!! go!"subTo")) (Val #x)) (Val #y))
    {{ RET #(); ∃ (r : GoArray w64 9), z ↦ r ∗ x ↦ a ∗ y ↦ b ∗ ⌜Encodes r ((u+p-v)%p)⌝ }} := by
  wp_start_folded as ⟨Z,X,Y⟩
  wp_apply wp_field_subTo z x y (DFrac.own 1) iprop(x ↦ a ∗ y ↦ b)
    a.arr b.arr ha.len hb.len ha.small hb.small
    $$ [$Hpkg $X $Y Z] as ⟨%r,Z,⟨X,Y⟩,%hr⟩
  · iintro X Y
    iexists old
    iframe
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_addLeft_encodes (x y : Loc)
    {a b : GoArray w64 9} {u v : Nat} (ha : Encodes a u) (hb : Encodes b v) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       x ↦ a ∗ y ↦ b }}
      (App (App (Val (x @!! go.GoType.PointerType field.ty @!! go!"addTo")) (Val #x)) (Val #y))
    {{ RET #(); ∃ (r : GoArray w64 9), x ↦ r ∗ y ↦ b ∗ ⌜Encodes r ((u+v)%p)⌝ }} := by
  wp_start_folded as ⟨X,Y⟩
  wp_apply wp_field_addTo x x y (DFrac.own 1) iprop(y ↦ b)
    a.arr b.arr ha.len hb.len ha.small (Nat.le_of_lt hb.small)
    $$ [$Hpkg $X $Y] as ⟨%r,Z,Y,%hr⟩
  · iintro X Y
    iexists a
    iframe
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_subLeft_encodes (x y : Loc)
    {a b : GoArray w64 9} {u v : Nat} (ha : Encodes a u) (hb : Encodes b v) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       x ↦ a ∗ y ↦ b }}
      (App (App (Val (x @!! go.GoType.PointerType field.ty @!! go!"subTo")) (Val #x)) (Val #y))
    {{ RET #(); ∃ (r : GoArray w64 9), x ↦ r ∗ y ↦ b ∗ ⌜Encodes r ((u+p-v)%p)⌝ }} := by
  wp_start_folded as ⟨X,Y⟩
  wp_apply wp_field_subTo x x y (DFrac.own 1) iprop(y ↦ b)
    a.arr b.arr ha.len hb.len ha.small hb.small
    $$ [$Hpkg $X $Y] as ⟨%r,Z,Y,%hr⟩
  · iintro X Y
    iexists a
    iframe
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_subRight_encodes (x y : Loc)
    {a b : GoArray w64 9} {u v : Nat} (ha : Encodes a u) (hb : Encodes b v) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       x ↦ a ∗ y ↦ b }}
      (App (App (Val (y @!! go.GoType.PointerType field.ty @!! go!"subTo")) (Val #x)) (Val #y))
    {{ RET #(); ∃ (r : GoArray w64 9), y ↦ r ∗ x ↦ a ∗ ⌜Encodes r ((u+p-v)%p)⌝ }} := by
  wp_start_folded as ⟨X,Y⟩
  wp_apply wp_field_subTo y x y (DFrac.own 1) iprop(x ↦ a)
    a.arr b.arr ha.len hb.len ha.small hb.small
    $$ [$Hpkg $X $Y] as ⟨%r,Z,X,%hr⟩
  · iintro X Y
    iexists b
    iframe
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_addTwice_encodes (z x : Loc) (old : GoArray w64 9)
    {a : GoArray w64 9} {u : Nat} (ha : Encodes a u) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       z ↦ old ∗ x ↦ a }}
      (App (App (Val (z @!! go.GoType.PointerType field.ty @!! go!"addTo")) (Val #x)) (Val #x))
    {{ RET #(); ∃ (r : GoArray w64 9), z ↦ r ∗ x ↦ a ∗ ⌜Encodes r ((u+u)%p)⌝ }} := by
  wp_start_folded as ⟨Z,X⟩
  icases (typedPointsto_half_split x a 1).1 $$ X with ⟨X,Y⟩
  wp_apply wp_field_addTo z x x (DFrac.own (1 : Qp).half) iprop(x ↦ a)
    a.arr a.arr ha.len ha.len ha.small (Nat.le_of_lt ha.small)
    $$ [$Hpkg $X $Y Z] as ⟨%r,Z,X,%hr⟩
  · iintro X Y
    iexists old
    iframe Z
    iapply (typedPointsto_half_split x a 1).2
    iframe
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [ha.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_addSelf_encodes (x : Loc)
    {a : GoArray w64 9} {u : Nat} (ha : Encodes a u) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       x ↦ a }}
      (App (App (Val (x @!! go.GoType.PointerType field.ty @!! go!"addTo")) (Val #x)) (Val #x))
    {{ RET #(); ∃ (r : GoArray w64 9), x ↦ r ∗ ⌜Encodes r ((u+u)%p)⌝ }} := by
  wp_start_folded as X
  icases (typedPointsto_half_split x a 1).1 $$ X with ⟨X,Y⟩
  wp_apply wp_field_addTo x x x (DFrac.own (1 : Qp).half) iprop(True)
    a.arr a.arr ha.len ha.len ha.small (Nat.le_of_lt ha.small)
    $$ [$Hpkg $X $Y] as ⟨%r,Z,-,%hr⟩
  · iintro X Y
    iexists a
    isplitl [X Y]
    · iapply (typedPointsto_half_split x a 1).2
      iframe
    ipureintro
    trivial
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [ha.eq] at hr
  exact Encodes.mod _ _ hr

end
end Perennial
