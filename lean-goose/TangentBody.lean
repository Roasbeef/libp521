import TangentAlias
import TangentWords
import PointAdd

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 Limbs

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

private theorem repair_encoded (a : Spec.Triple) (z y : GoArray w64 9)
    (hz : Encodes z a.z) (hy : Encodes y a.rawDoubles.y) :
    Encodes (array.mk 9 (y.arr.set 0 (y.arr[0]?.getD (W64 0) |||
      Spec.Triple.Tangent.mask z.arr))) a.fourDoubles.y := by
  obtain ⟨ys⟩ := y
  cases ys with
  | nil => exact absurd hy.len (by decide)
  | cons lo ys =>
    have eq := Spec.Triple.Tangent.repair_correct a z.arr lo ys hz.eq hy.eq
    refine ⟨hy.len,?_,eq⟩
    change Spec.Triple.Tangent.decode ((lo ||| Spec.Triple.Tangent.mask z.arr) :: ys) < p
    rw [eq]
    by_cases h : a.z = 0
    · rw [Spec.Triple.fourDoubles_infinity a h]
      exact (by decide : 1 < p)
    · simpa [Spec.Triple.fourDoubles,h] using (hy.eq ▸ hy.small : a.rawDoubles.y < p)

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- Two products overwrite their left operand after reading all the limbs.
theorem wp_mulLeft_encodes (x y : Loc)
    {a b : GoArray w64 9} {u v : Nat} (ha : Encodes a u) (hb : Encodes b v) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       x ↦ a ∗ y ↦ b }}
      (App (App (Val (x @!! go.GoType.PointerType field.ty @!! go!"mulTo")) (Val #x)) (Val #y))
    {{ RET #(); ∃ (r : GoArray w64 9), x ↦ r ∗ y ↦ b ∗ ⌜Encodes r ((u*v)%p)⌝ }} := by
  wp_start_folded as ⟨X,Y⟩
  wp_apply wp_field_mulLeft x y a.arr b.arr ha.len hb.len ha.small hb.small
    $$ [$Hpkg $X $Y] as ⟨%r,Z,Y,%hr⟩
  iapply HΦ
  iexists r
  iframe
  ipureintro
  rw [ha.eq,hb.eq] at hr
  exact Encodes.mod _ _ hr

theorem wp_point_fourDoubles (q : point) (a : Spec.Triple) (h : PointEncodes q a) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (q @!! point.ty @!! go!"fourDoubles")) (Val #()))
    {{ (r : point), RET #r; ⌜PointEncodes r a.fourDoubles⌝ }} := by
  obtain ⟨hx,hy,hz⟩ := h
  wp_start
  wp_auto
  icases x with X
  icases z with Z
  icases typedPointsto_split _ _ _ $$ p with p
  simp only [TypedPointsto.typedPointstoDef]
  icases p with ⟨x,y,z,-⟩
  wp_apply wp_squareTo_encodes _ _ _ hz
    $$ [$Hpkg $z2 $Z] as ⟨%zsq,z2,Z,%hzsq⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hx hz
    $$ [$Hpkg $X $x $Z] as ⟨%x0,X,x,Z,%hx0⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hy hzsq
    $$ [$Hpkg $n $y $z2] as ⟨%ny,n,y,z2,%hny⟩
  wp_apply wp_addSelf_encodes _ hny
    $$ [$Hpkg $n] as ⟨%n0,n,%hn0⟩
  wp_apply wp_squareTo_encodes _ _ _ hx
    $$ [$Hpkg $a $x] as ⟨%xx,a,x,%hxx⟩
  wp_apply wp_subLeft_encodes _ _ hxx hzsq
    $$ [$Hpkg $a $z2] as ⟨%sub,a,z2,%hsub⟩
  wp_apply wp_mulLeft_encodes _ _ hsub hzsq
    $$ [$Hpkg $a $z2] as ⟨%a0,a,z2,%ha0⟩
  wp_apply wp_addTwice_encodes _ _ _ ha0
    $$ [$Hpkg $l $a] as ⟨%l2a,l,a,%hl2a⟩
  wp_apply wp_addLeft_encodes _ _ hl2a ha0
    $$ [$Hpkg $l $a] as ⟨%l0,l,a,%hl0⟩

  -- The first three passes advance the state. The fourth exits via break.
  let initial := Spec.Triple.Tangent.start Spec.Triple.add Spec.Triple.minus Spec.Triple.mul a.x a.y a.z
  let next := Spec.Triple.Tangent.step Spec.Triple.add Spec.Triple.minus Spec.Triple.mul false
  let state (j : Nat) : Spec.Triple.Tangent.State Nat :=
    Nat.rec initial (fun _ s => next s) j
  icases «$range_i» with counter
  ihave HI : (∃ (j : Nat) (Xv Nv Lv Zv av bv dv d2v gv vv l2v : GoArray w64 9) (idx : w64),
      "%Hj" ∷ ⌜j ≤ 3 ∧ Encodes Xv (state j).x ∧ Encodes Nv (state j).n ∧
          Encodes Lv (state j).l ∧ Encodes Zv (state j).z⌝ ∗
      "counter" ∷ «$range_i_ptr» ↦ W64 j ∗ "i" ∷ i_ptr ↦ idx ∗
      "X" ∷ x_ptr ↦ Xv ∗ "n" ∷ n_ptr ↦ Nv ∗ "l" ∷ l_ptr ↦ Lv ∗ "Z" ∷ z_ptr ↦ Zv ∗
      "a" ∷ a_ptr ↦ av ∗ "b" ∷ b_ptr ↦ bv ∗ "d" ∷ d_ptr ↦ dv ∗
      "d2" ∷ d2_ptr ↦ d2v ∗ "g" ∷ g_ptr ↦ gv ∗ "v" ∷ v_ptr ↦ vv ∗
      "l2" ∷ l2_ptr ↦ l2v) $$ [counter i X n l Z a b d d2 g v l2]
  · iexists 0,x0,n0,l0,q.z',a0,(zero_val field),(zero_val field),(zero_val field),
      (zero_val field),(zero_val field),(zero_val field),(zero_val w64)
    iframe
    ipureintro
    exact ⟨by decide,hx0,hn0,hl0,hz⟩
  wp_for HI
  obtain ⟨hj,hX,hN,hL,hZ⟩ := Hj
  wp_if_destruct
  rotate_left
  · exfalso
    word
  wp_apply wp_mulLeft_encodes _ _ hZ hN
    $$ [$Hpkg $Z $n] as ⟨%zn,Z,n,%hzn⟩
  wp_apply wp_squareTo_encodes _ _ _ hN
    $$ [$Hpkg $g $n] as ⟨%ng,g,n,%hng⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hng hX
    $$ [$Hpkg $v $g $X] as ⟨%nv,v,g,X,%hnv⟩
  wp_apply wp_squareTo_encodes _ _ _ hL
    $$ [$Hpkg $l2 $l] as ⟨%nl2,l2,l,%hnl2⟩
  wp_apply wp_addTwice_encodes _ _ _ hnv
    $$ [$Hpkg $a $v] as ⟨%va,a,v,%hva⟩
  wp_apply wp_subTo_encodes _ _ _ _ hnl2 hva
    $$ [$Hpkg $X $l2 $a] as ⟨%nx,X,l2,a,%hnx⟩
  wp_apply wp_subTo_encodes _ _ _ _ hnv hnx
    $$ [$Hpkg $d $v $X] as ⟨%nd,d,v,X,%hnd⟩
  wp_if_destruct
  rotate_left
  · have lt : j < 3 := by word
    wp_apply wp_squareTo_encodes _ _ _ hnd
      $$ [$Hpkg $d2 $d] as ⟨%nd2,d2,d,%hnd2⟩
    wp_apply wp_addTo_encodes _ _ _ _ hL hnd
      $$ [$Hpkg $a $l $d] as ⟨%ld,a,l,d,%hld⟩
    wp_apply wp_subTo_encodes _ _ _ _ hld hng
      $$ [$Hpkg $b $a $g] as ⟨%bm,b,a,g,%hbm⟩
    wp_apply wp_addLeft_encodes _ _ hld hng
      $$ [$Hpkg $a $g] as ⟨%ap,a,g,%hap⟩
    wp_apply wp_mulTo_encodes _ _ _ _ hap hbm
      $$ [$Hpkg $n $a $b] as ⟨%nab,n,a,b,%hnab⟩
    wp_apply wp_subLeft_encodes _ _ hnab hnl2
      $$ [$Hpkg $n $l2] as ⟨%nm,n,l2,%hnm⟩
    wp_apply wp_subLeft_encodes _ _ hnm hnd2
      $$ [$Hpkg $n $d2] as ⟨%nn,n,d2,%hnn⟩
    wp_apply wp_mulTo_encodes _ _ _ _ hL hnn
      $$ [$Hpkg $a $l $n] as ⟨%ln,a,l,n,%hln⟩
    wp_apply wp_subTo_encodes _ _ _ _ hnd2 hln
      $$ [$Hpkg $l $d2 $a] as ⟨%nl,l,d2,a,%hnl⟩
    wp_for_post
    iframe
    iexists (j+1),nx,nn,nl,zn,ln,bm,nd,nd2,ng,nv,nl2,(W64 j)
    rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word]
    iframe
    ipureintro
    rw [show state (j+1) = next (state j) from rfl]
    exact ⟨by omega,hnx,hnn,hnl,hzn⟩
  have done : j = 3 := by word
  subst j
  wp_apply wp_mulTo_encodes _ _ _ _ hL hnd
    $$ [$Hpkg $a $l $d] as ⟨%ld,a,l,d,%hld⟩
  wp_apply wp_squareTo_encodes _ _ _ hng
    $$ [$Hpkg $b $g] as ⟨%g2,b,g,%hg2⟩
  wp_apply wp_addSelf_encodes _ hld
    $$ [$Hpkg $a] as ⟨%ld2,a,%hld2⟩
  wp_apply wp_subTo_encodes _ _ _ _ hld2 hg2
    $$ [$Hpkg $n $a $b] as ⟨%nn,n,a,b,%hnn⟩
  wp_for_post
  wp_apply wp_squareTo_encodes _ _ _ hzn
    $$ [$Hpkg $z2 $Z] as ⟨%zz2,z2,Z,%hzz2⟩
  wp_apply wp_addSelf_encodes _ hzn
    $$ [$Hpkg $Z] as ⟨%zout,Z,%hzout⟩
  ihave %hn := typedPointsto_not_null _ _ _ $$ r
  icases typedPointsto_split _ _ _ $$ r with r
  simp only [TypedPointsto.typedPointstoDef]
  icases r with ⟨rx,ry,rz,-⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hnx hzout
    $$ [$Hpkg $rx $X $Z] as ⟨%xf,rx,X,Z,%hxf⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hzz2 hzout
    $$ [$Hpkg $rz $z2 $Z] as ⟨%zf,rz,z2,Z,%hzf⟩

  -- After j iterations nz holds the OR of the first j input limbs.
  let partialOr := fun j => (q.z'.arr.take j).foldl (· ||| ·) (0 : w64)
  ihave HJ : (∃ (j : Nat) (prevWord : w64),
      "%Hj" ∷ ⌜j ≤ 9⌝ ∗ "i" ∷ i_ptr ↦ W64 j ∗
      "w" ∷ w_ptr ↦ prevWord ∗ "nz" ∷ nz_ptr ↦ partialOr j) $$ [i w nz]
  · iexists 0,(zero_val w64)
    iframe
    ipureintro
    decide
  wp_for HJ
  wp_if_destruct
  · have inside : j < q.z'.arr.length := by rw [hz.len]; word
    rw [show sint.Z (W64 (j : Int)) = j by word]
    wp_auto
    rw [show sint.nat (W64 (j : Int)) = j by unfold sint.nat; word,
      List.getElem?_eq_getElem inside]
    wp_auto
    wp_for_post
    iframe
    iexists (j+1),q.z'.arr[j]
    rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word]
    have step : partialOr (j+1) = partialOr j ||| q.z'.arr[j] := by
      unfold partialOr
      rw [List.take_succ_eq_append_getElem inside,List.foldl_append]
      rfl
    rw [step]
    iframe
    ipureintro
    word
  have all : j = 9 := by word
  subst j
  wp_apply readWord _ _ _ (by decide) $$ ry as ry
  wp_apply writeWord _ _ _ _ (by decide) $$ ry as ry
  have or_eq : partialOr 9 = q.z'.arr.foldl (· ||| ·) (0 : w64) := by
    unfold partialOr
    rw [← hz.len,List.take_length]
  let repaired := array.mk 9 (nn.arr.set 0 (nn.arr[0]?.getD (W64 0) |||
    Spec.Triple.Tangent.mask q.z'.arr))
  rw [or_eq,BitVec.ushiftRight_eq']
  ihave r : (r_ptr ↦ point.mk xf repaired zf) $$ [rx ry rz]
  · iapply typedPointsto_combine _ _ _ hn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_auto
  iapply HΦ
  ipureintro
  have input : Encodes nn a.rawDoubles.y := hnn
  refine ⟨hxf,?_,hzf⟩
  exact repair_encoded a q.z' nn hz input

end
end Perennial
