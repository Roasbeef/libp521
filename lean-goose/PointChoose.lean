import ScalarOps

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

variable [GooseExts]

-- After j iterations each coordinate has j selected limbs. The rest
-- still hold the zero value from the local declaration of r.
private def partialPoint (p q : point) (bit : w64) (j : Nat) :=
  point.mk
    (array.mk 9 (choosePrefix p.x'.arr q.x'.arr bit j))
    (array.mk 9 (choosePrefix p.y'.arr q.y'.arr bit j))
    (array.mk 9 (choosePrefix p.z'.arr q.z'.arr bit j))

def pointWidth (p : point) :=
  p.x'.arr.length = 9 ∧ p.y'.arr.length = 9 ∧ p.z'.arr.length = 9

private theorem all_limbs (p q : point) (bit : w64) (hp : pointWidth p) (hq : pointWidth q) :
    partialPoint p q bit 9 = if bit = 0 then p else q := by
  rw [partialPoint,choose_done _ _ _ hp.1 hq.1,choose_done _ _ _ hp.2.1 hq.2.1,
    choose_done _ _ _ hp.2.2 hq.2.2]
  split <;> rfl

variable [go_gctx : GoGlobalContext] [GooseSemantics] [GooseInterp]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

set_option maxHeartbeats 1400000

theorem wp_point_choose (p q : point) (bit : w64)
    (hp : pointWidth p) (hq : pointWidth q) (hbit : bit = 0 ∨ bit = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (Val (p @!! point.ty @!! go!"choose")) (Val #q)) (Val #bit))
    {{ RET #(if bit = 0 then p else q); True }} := by
  wp_start
  wp_auto
  ihave HI : (∃ (j : Nat),
      "%Hj" ∷ ⌜j ≤ 9⌝ ∗
      "i" ∷ i_ptr ↦ W64 j ∗
      "r" ∷ r_ptr ↦ partialPoint p q bit j) $$ [i r]
  · iexists 0
    rw [show partialPoint p q bit 0 = zero_val point by rfl]
    iframe
    ipureintro
    decide
  wp_for HI
  wp_if_destruct
  · ihave %hn := typedPointsto_not_null _ _ _ $$ r
    ihave %hpnn := typedPointsto_not_null _ _ _ $$ p
    ihave %hqnn := typedPointsto_not_null _ _ _ $$ q
    iStructNamed p
    irename x => px
    irename y => py
    irename z => pz
    iStructNamed q
    irename x => qx
    irename y => qy
    irename z => qz
    iStructNamed r
    have idx : sint.Z (W64 ↑j) = (j : Int) := by word
    have range : 0 ≤ sint.Z (W64 ↑j) ∧ sint.Z (W64 ↑j) < 9 := by word
    rw [ite_eq_left range]
    wp_apply readWord _ _ _ range $$ px as px
    rw [ite_eq_left range]
    wp_apply readWord _ _ _ range $$ qx as qx
    wp_apply wp_chooseWord _ _ _ hbit
    rw [ite_eq_left range]
    wp_apply writeWord _ _ _ _ range $$ x as x
    rw [ite_eq_left range]
    wp_apply readWord _ _ _ range $$ py as py
    rw [ite_eq_left range]
    wp_apply readWord _ _ _ range $$ qy as qy
    wp_apply wp_chooseWord _ _ _ hbit
    rw [ite_eq_left range]
    wp_apply writeWord _ _ _ _ range $$ y as y
    rw [ite_eq_left range]
    wp_apply readWord _ _ _ range $$ pz as pz
    rw [ite_eq_left range]
    wp_apply readWord _ _ _ range $$ qz as qz
    wp_apply wp_chooseWord _ _ _ hbit
    rw [ite_eq_left range]
    wp_apply writeWord _ _ _ _ range $$ z as z
    ihave p : (p_ptr ↦ p) $$ [px py pz]
    · iapply typedPointsto_combine _ _ _ hpnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave q : (q_ptr ↦ q) $$ [qx qy qz]
    · iapply typedPointsto_combine _ _ _ hqnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    wp_for_post
    iframe
    iexists (j+1)
    rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word,idx,Int.toNat_natCast]
    isplit
    · ipureintro
      word
    iframe
    iapply typedPointsto_combine _ _ _ hn
    simp only [TypedPointsto.typedPointstoDef,partialPoint,choosePrefix]
    iframe
  · have done : j = 9 := by word
    subst j
    rw [all_limbs p q bit hp hq]
    wp_end

end
end Perennial
