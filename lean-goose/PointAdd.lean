import Element
import PointModel

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 Limbs

set_option exponentiation.threshold 2048

def PointEncodes [GooseExts] (q : point) (a : Spec.Triple) :=
  Encodes q.x' a.x ∧ Encodes q.y' a.y ∧ Encodes q.z' a.z

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option maxHeartbeats 6000000
-- The final fourfold sum uses the doubled YZ term and the saved Y square.
theorem wp_point_double (q : point) (a : Spec.Triple) (h : PointEncodes q a) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (q @!! point.ty @!! go!"double")) (Val #()))
    {{ (r : point), RET #r; ⌜PointEncodes r a.twice⌝ }} := by
  obtain ⟨hx,hy,hz⟩ := h
  wp_start
  wp_auto
  iStructNamed p
  wp_method_call
  wp_auto
  wp_apply wp_square_encodes hx as %xx %hxx
  wp_method_call
  wp_auto
  wp_apply wp_square_encodes hy as %yy %hyy
  wp_method_call
  wp_auto
  wp_apply wp_square_encodes hz as %zz %hzz
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hx hy as %mxy %hmxy
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hy hz as %myz %hmyz
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hx hz as %mxz %hmxz
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hmxy hmxy as %xy %hxy
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hmyz hmyz as %yz %hyz
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hmxz hmxz as %xz %hxz
  wp_apply wp_curveB
  wp_apply wp_mul_encodes b_encodes hzz as %bzz %hbzz
  wp_method_call
  wp_auto
  wp_apply wp_sub_encodes hxz hbzz as %s %hs
  wp_apply wp_triple_encodes hs as %u %hu
  wp_method_call
  wp_auto
  wp_apply wp_triple_encodes hzz as %z3 %hz3
  wp_apply wp_curveB
  wp_apply wp_mul_encodes b_encodes hxz as %bxz %hbxz
  wp_apply wp_sub_encodes hbxz hz3 as %t %ht
  wp_apply wp_sub_encodes ht hxx as %k %hk
  wp_apply wp_triple_encodes hk as %v %hv
  wp_method_call
  wp_auto
  wp_apply wp_sub_encodes hxx hzz as %w0 %hw0
  wp_apply wp_triple_encodes hw0 as %w %hw
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hyy hu as %pos %hpos
  wp_method_call
  wp_auto
  wp_apply wp_sub_encodes hyy hu as %neg %hneg
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hyz hyy as %z0 %hz0
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hz0 hz0 as %z1 %hz1
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hyz hv as %yv %hyv
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hxy hpos as %xp %hxp
  wp_apply wp_sub_encodes hxp hyv as %xout %hxout
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hw hv as %wv %hwv
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hpos hneg as %pn %hpn
  wp_apply wp_add_encodes hpn hwv as %yout %hyout
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hz1 hz1 as %zout %hzout
  iapply HΦ
  ipureintro
  exact ⟨hxout,hyout,hzout⟩

-- The proof handles the diagonal sum first for each mixed term.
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
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hax hbx as %xx %hxx
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hay hby as %yy %hyy
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes haz hbz as %zz %hzz

  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hxx hyy as %dxy %hdxy
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hbx hby as %bxy %hbxy
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hax hay as %axy %haxy
  wp_apply wp_mul_encodes haxy hbxy as %mxy %hmxy
  wp_apply wp_sub_encodes hmxy hdxy as %xy %hxy

  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hyy hzz as %dyz %hdyz
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hby hbz as %byz %hbyz
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hay haz as %ayz %hayz
  wp_apply wp_mul_encodes hayz hbyz as %myz %hmyz
  wp_apply wp_sub_encodes hmyz hdyz as %yz %hyz

  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hxx hzz as %dxz %hdxz
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hbx hbz as %bxz %hbxz
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hax haz as %axz %haxz
  wp_apply wp_mul_encodes haxz hbxz as %mxz %hmxz
  wp_apply wp_sub_encodes hmxz hdxz as %xz %hxz

  wp_apply wp_curveB
  wp_apply wp_mul_encodes b_encodes hzz as %bzz %hbzz
  wp_method_call
  wp_auto
  wp_apply wp_sub_encodes hxz hbzz as %s %hs
  wp_apply wp_triple_encodes hs as %u %hu
  wp_method_call
  wp_auto
  wp_apply wp_triple_encodes hzz as %z3 %hz3
  wp_apply wp_curveB
  wp_apply wp_mul_encodes b_encodes hxz as %bxz %hbxz
  wp_apply wp_sub_encodes hbxz hz3 as %t %ht
  wp_apply wp_sub_encodes ht hxx as %k %hk
  wp_apply wp_triple_encodes hk as %v %hv
  wp_method_call
  wp_auto
  wp_apply wp_sub_encodes hxx hzz as %w0 %hw0
  wp_apply wp_triple_encodes hw0 as %w %hw
  wp_method_call
  wp_auto
  wp_apply wp_add_encodes hyy hu as %pos %hpos
  wp_method_call
  wp_auto
  wp_apply wp_sub_encodes hyy hu as %neg %hneg
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hyz hv as %yv %hyv
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hxy hpos as %xp %hxp
  wp_apply wp_sub_encodes hxp hyv as %xout %hxout
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hw hv as %wv %hwv
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hpos hneg as %pn %hpn
  wp_apply wp_add_encodes hpn hwv as %yout %hyout
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hxy hw as %xw %hxw
  wp_method_call
  wp_auto
  wp_apply wp_mul_encodes hyz hneg as %yn %hyn
  wp_apply wp_add_encodes hyn hxw as %zout %hzout
  iapply HΦ
  ipureintro
  exact ⟨hxout,hyout,hzout⟩

end
end Perennial
