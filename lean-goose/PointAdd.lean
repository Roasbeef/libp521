import Element
import PointModel

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521

set_option exponentiation.threshold 2048

def PointEncodes [GooseExts] (q : point) (a : Spec.Triple) :=
  Encodes q.x' a.x ∧ Encodes q.y' a.y ∧ Encodes q.z' a.z

-- Both operations compute the same X and Y. Doubling replaces the last
-- sum with four times the product of the mixed YZ term and Y squared.
open Spec.Triple in
def finishPoint (xx yy zz xy yz xz : Nat) (doubling : Bool) : Spec.Triple :=
  let u := triple (minus xz (mul Spec.coeffB zz))
  let v := triple (minus (minus (mul Spec.coeffB xz) (triple zz)) xx)
  let w := triple (minus xx zz)
  let plus := add yy u
  let neg := minus yy u
  let dup := fun a => add a a
  ⟨minus (mul xy plus) (mul yz v),add (mul plus neg) (mul w v),
   if doubling then dup (dup (mul yz yy)) else add (mul yz neg) (mul xy w)⟩

private theorem triple_sum (x : Nat) : ((x+x)%p+x)%p = 3*x%p := by
  rw [Nat.mod_add_mod,show x+x+x = 3*x by omega]

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option maxHeartbeats 6000000

theorem wp_finish (lxx lyy lzz lxy lyz lxz : Loc) (doubling : Bool)
    {xx yy zz xy yz xz : GoArray w64 9} {XX YY ZZ XY YZ XZ : Nat}
    (hxx : Encodes xx XX) (hyy : Encodes yy YY) (hzz : Encodes zz ZZ)
    (hxy : Encodes xy XY) (hyz : Encodes yz YZ) (hxz : Encodes xz XZ) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       lxx ↦ xx ∗ lyy ↦ yy ∗ lzz ↦ zz ∗ lxy ↦ xy ∗ lyz ↦ yz ∗ lxz ↦ xz }}
      (App (App (App (App (App (App (App
        (Val (@! github_com.roasbeef.libp521.internal.curve.finish)) (Val #lxx))
        (Val #lyy)) (Val #lzz)) (Val #lxy)) (Val #lyz)) (Val #lxz)) (Val #doubling))
    {{ (r : point), RET #r; ⌜PointEncodes r (finishPoint XX YY ZZ XY YZ XZ doubling)⌝ }} := by
  wp_start as ⟨XX,YY,ZZ,XY,YZ,XZ⟩
  wp_auto
  wp_apply wp_curveB
  ihave %hn := typedPointsto_not_null _ _ _ $$ r
  iStructNamed r
  wp_apply wp_mulTo_encodes _ _ _ _ b_encodes hzz
    $$ [$Hpkg $a $b $ZZ] as ⟨%bzz,a,b,ZZ,%hbzz⟩
  wp_apply wp_subRight_encodes _ _ hxz hbzz
    $$ [$Hpkg $XZ $a] as ⟨%s,a,XZ,%hs⟩
  wp_apply wp_addTwice_encodes _ _ _ hs
    $$ [$Hpkg $u $a] as ⟨%u2,u,a,%hu2⟩
  wp_apply wp_addLeft_encodes _ _ hu2 hs
    $$ [$Hpkg $u $a] as ⟨%u3,u,a,%hu3⟩
  rw [triple_sum] at hu3

  wp_apply wp_mulTo_encodes _ _ _ _ b_encodes hxz
    $$ [$Hpkg $a $b $XZ] as ⟨%bxz,a,b,XZ,%hbxz⟩
  wp_apply wp_addTwice_encodes _ _ _ hzz
    $$ [$Hpkg $c $ZZ] as ⟨%z2,c,ZZ,%hz2⟩
  wp_apply wp_addLeft_encodes _ _ hz2 hzz
    $$ [$Hpkg $c $ZZ] as ⟨%z3,c,ZZ,%hz3⟩
  rw [triple_sum] at hz3
  wp_apply wp_subLeft_encodes _ _ hbxz hz3
    $$ [$Hpkg $a $c] as ⟨%t,a,c,%ht⟩
  wp_apply wp_subLeft_encodes _ _ ht hxx
    $$ [$Hpkg $a $XX] as ⟨%k,a,XX,%hk⟩
  wp_apply wp_addTwice_encodes _ _ _ hk
    $$ [$Hpkg $v $a] as ⟨%v2,v,a,%hv2⟩
  wp_apply wp_addLeft_encodes _ _ hv2 hk
    $$ [$Hpkg $v $a] as ⟨%v3,v,a,%hv3⟩
  rw [triple_sum] at hv3

  wp_apply wp_subTo_encodes _ _ _ _ hxx hzz
    $$ [$Hpkg $a $XX $ZZ] as ⟨%w0,a,XX,ZZ,%hw0⟩
  wp_apply wp_addTwice_encodes _ _ _ hw0
    $$ [$Hpkg $w $a] as ⟨%w2,w,a,%hw2⟩
  wp_apply wp_addLeft_encodes _ _ hw2 hw0
    $$ [$Hpkg $w $a] as ⟨%w3,w,a,%hw3⟩
  rw [triple_sum] at hw3

  wp_apply wp_addTo_encodes _ _ _ _ hyy hu3
    $$ [$Hpkg $plus $YY $u] as ⟨%pos,plus,YY,u,%hpos⟩
  wp_apply wp_subTo_encodes _ _ _ _ hyy hu3
    $$ [$Hpkg $minus $YY $u] as ⟨%neg,minus,YY,u,%hneg⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hxy hpos
    $$ [$Hpkg $a $XY $plus] as ⟨%xp,a,XY,plus,%hxp⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hyz hv3
    $$ [$Hpkg $c $YZ $v] as ⟨%yv,c,YZ,v,%hyv⟩
  wp_apply wp_subTo_encodes _ _ _ _ hxp hyv
    $$ [$Hpkg $x $a $c] as ⟨%xout,x,a,c,%hxout⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hpos hneg
    $$ [$Hpkg $a $plus $minus] as ⟨%pn,a,plus,minus,%hpn⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hw3 hv3
    $$ [$Hpkg $c $w $v] as ⟨%wv,c,w,v,%hwv⟩
  wp_apply wp_addTo_encodes _ _ _ _ hpn hwv
    $$ [$Hpkg $y $a $c] as ⟨%yout,y,a,c,%hyout⟩
  cases doubling <;> wp_auto
  · wp_apply wp_mulTo_encodes _ _ _ _ hyz hneg
      $$ [$Hpkg $a $YZ $minus] as ⟨%yn,a,YZ,minus,%hyn⟩
    wp_apply wp_mulTo_encodes _ _ _ _ hxy hw3
      $$ [$Hpkg $c $XY $w] as ⟨%xw,c,XY,w,%hxw⟩
    wp_apply wp_addTo_encodes _ _ _ _ hyn hxw
      $$ [$Hpkg $z $a $c] as ⟨%zout,z,a,c,%hzout⟩
    ihave r : (r_ptr ↦ point.mk xout yout zout) $$ [x y z]
    · iapply typedPointsto_combine _ _ _ hn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    wp_auto
    iapply HΦ
    ipureintro
    simp only [PointEncodes,finishPoint,Spec.Triple.add,Spec.Triple.minus,
      Spec.Triple.mul,Spec.Triple.triple,Bool.false_eq_true,↓reduceIte]
    exact ⟨hxout,hyout,hzout⟩
  · wp_apply wp_mulTo_encodes _ _ _ _ hyz hyy
      $$ [$Hpkg $a $YZ $YY] as ⟨%z0,a,YZ,YY,%hz0⟩
    wp_apply wp_addSelf_encodes _ hz0
      $$ [$Hpkg $a] as ⟨%z1,a,%hz1⟩
    wp_apply wp_addTwice_encodes _ _ _ hz1
      $$ [$Hpkg $z $a] as ⟨%zout,z,a,%hzout⟩
    ihave r : (r_ptr ↦ point.mk xout yout zout) $$ [x y z]
    · iapply typedPointsto_combine _ _ _ hn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    wp_auto
    iapply HΦ
    ipureintro
    simp only [PointEncodes,finishPoint,Spec.Triple.add,Spec.Triple.minus,
      Spec.Triple.mul,Spec.Triple.triple,↓reduceIte]
    exact ⟨hxout,hyout,hzout⟩

theorem wp_point_double (q : point) (a : Spec.Triple) (h : PointEncodes q a) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (q @!! point.ty @!! go!"double")) (Val #()))
    {{ (r : point), RET #r; ⌜PointEncodes r a.twice⌝ }} := by
  obtain ⟨hx,hy,hz⟩ := h
  wp_start
  wp_auto
  iStructNamed p
  wp_apply wp_squareTo_encodes _ _ _ hx
    $$ [$Hpkg $xx $x] as ⟨%xx,xx,x,%hxx⟩
  wp_apply wp_squareTo_encodes _ _ _ hy
    $$ [$Hpkg $yy $y] as ⟨%yy,yy,y,%hyy⟩
  wp_apply wp_squareTo_encodes _ _ _ hz
    $$ [$Hpkg $zz $z] as ⟨%zz,zz,z,%hzz⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hx hy
    $$ [$Hpkg $xy $x $y] as ⟨%mxy,xy,x,y,%hmxy⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hy hz
    $$ [$Hpkg $yz $y $z] as ⟨%myz,yz,y,z,%hmyz⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hx hz
    $$ [$Hpkg $xz $x $z] as ⟨%mxz,xz,x,z,%hmxz⟩
  wp_apply wp_addSelf_encodes _ hmxy
    $$ [$Hpkg $xy] as ⟨%xy,xy,%hxy⟩
  wp_apply wp_addSelf_encodes _ hmyz
    $$ [$Hpkg $yz] as ⟨%yz,yz,%hyz⟩
  wp_apply wp_addSelf_encodes _ hmxz
    $$ [$Hpkg $xz] as ⟨%xz,xz,%hxz⟩
  wp_apply wp_finish _ _ _ _ _ _ true hxx hyy hzz hxy hyz hxz
    $$ [$Hpkg $xx $yy $zz $xy $yz $xz] as %r %hr
  iapply HΦ
  ipureintro
  simp only [PointEncodes,finishPoint,Spec.Triple.twice,Spec.Triple.add,Spec.Triple.minus,
    Spec.Triple.mul,Spec.Triple.triple,↓reduceIte] at hr ⊢
  exact hr

theorem wp_point_add (a b : point) (s t : Spec.Triple)
    (ha : PointEncodes a s) (hb : PointEncodes b t) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! point.ty @!! go!"add")) (Val #b))
    {{ (r : point), RET #r; ⌜PointEncodes r (s.sum t)⌝ }} := by
  obtain ⟨hax,hay,haz⟩ := ha
  obtain ⟨hbx,hby,hbz⟩ := hb
  wp_start
  wp_auto
  iStructNamed p
  irename x => px
  irename y => py
  irename z => pz
  iStructNamed q
  wp_apply wp_mulTo_encodes _ _ _ _ hax hbx
    $$ [$Hpkg $xx $px $x] as ⟨%xx,xx,px,x,%hxx⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hay hby
    $$ [$Hpkg $yy $py $y] as ⟨%yy,yy,py,y,%hyy⟩
  wp_apply wp_mulTo_encodes _ _ _ _ haz hbz
    $$ [$Hpkg $zz $pz $z] as ⟨%zz,zz,pz,z,%hzz⟩

  wp_apply wp_addTo_encodes _ _ _ _ hax hay
    $$ [$Hpkg $a $px $py] as ⟨%axy,a,px,py,%haxy⟩
  wp_apply wp_addTo_encodes _ _ _ _ hbx hby
    $$ [$Hpkg $b $x $y] as ⟨%bxy,b,x,y,%hbxy⟩
  wp_apply wp_mulTo_encodes _ _ _ _ haxy hbxy
    $$ [$Hpkg $xy $a $b] as ⟨%mxy,xy,a,b,%hmxy⟩
  wp_apply wp_addTo_encodes _ _ _ _ hxx hyy
    $$ [$Hpkg $a $xx $yy] as ⟨%dxy,a,xx,yy,%hdxy⟩
  wp_apply wp_subLeft_encodes _ _ hmxy hdxy
    $$ [$Hpkg $xy $a] as ⟨%xy,xy,a,%hxy⟩

  wp_apply wp_addTo_encodes _ _ _ _ hay haz
    $$ [$Hpkg $a $py $pz] as ⟨%ayz,a,py,pz,%hayz⟩
  wp_apply wp_addTo_encodes _ _ _ _ hby hbz
    $$ [$Hpkg $b $y $z] as ⟨%byz,b,y,z,%hbyz⟩
  wp_apply wp_mulTo_encodes _ _ _ _ hayz hbyz
    $$ [$Hpkg $yz $a $b] as ⟨%myz,yz,a,b,%hmyz⟩
  wp_apply wp_addTo_encodes _ _ _ _ hyy hzz
    $$ [$Hpkg $a $yy $zz] as ⟨%dyz,a,yy,zz,%hdyz⟩
  wp_apply wp_subLeft_encodes _ _ hmyz hdyz
    $$ [$Hpkg $yz $a] as ⟨%yz,yz,a,%hyz⟩

  wp_apply wp_addTo_encodes _ _ _ _ hax haz
    $$ [$Hpkg $a $px $pz] as ⟨%axz,a,px,pz,%haxz⟩
  wp_apply wp_addTo_encodes _ _ _ _ hbx hbz
    $$ [$Hpkg $b $x $z] as ⟨%bxz,b,x,z,%hbxz⟩
  wp_apply wp_mulTo_encodes _ _ _ _ haxz hbxz
    $$ [$Hpkg $xz $a $b] as ⟨%mxz,xz,a,b,%hmxz⟩
  wp_apply wp_addTo_encodes _ _ _ _ hxx hzz
    $$ [$Hpkg $a $xx $zz] as ⟨%dxz,a,xx,zz,%hdxz⟩
  wp_apply wp_subLeft_encodes _ _ hmxz hdxz
    $$ [$Hpkg $xz $a] as ⟨%xz,xz,a,%hxz⟩

  wp_apply wp_finish _ _ _ _ _ _ false hxx hyy hzz hxy hyz hxz
    $$ [$Hpkg $xx $yy $zz $xy $yz $xz] as %r %hr
  iapply HΦ
  ipureintro
  simp only [PointEncodes,finishPoint,Spec.Triple.sum,Spec.Triple.add,Spec.Triple.minus,
    Spec.Triple.mul,Spec.Triple.triple,Bool.false_eq_true,↓reduceIte] at hr ⊢
  exact hr

end
end Perennial
