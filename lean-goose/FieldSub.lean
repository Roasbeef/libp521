import FieldAdd

namespace Perennial.Limbs

-- Model the eight full-word complements in program order.
def flipLow (ys : List w64) : Nat → List w64
  | 0 => ys
  | i+1 =>
    let current := flipLow ys i
    current.set i (~~~(current[i]?.getD (W64 0)))

def complement (ys : List w64) :=
  let current := flipLow ys 8
  current.set 8 ((current[8]?.getD (W64 0)) ^^^ W64 511)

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

theorem wp_field_sub (a b : List w64)
    (ha : a.length = 9) (hb : b.length = 9)
    (hx : Limbs.valOf a < P521.p) (hy : Limbs.valOf b < P521.p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! field.ty @!! go!"sub")) (Val #(array.mk 9 b)))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = (Limbs.valOf a + P521.p - Limbs.valOf b)%P521.p⌝ }} := by
  wp_start
  wp_auto

  -- At iteration j, only the first j words of the private copy have
  -- been complemented. The top word stays intact until the loop exits.
  ihave HI : (∃ (j : Nat),
      "%Hj" ∷ ⌜j ≤ 8⌝ ∗
      "i" ∷ i_ptr ↦ W64 j ∗
      "y" ∷ y_ptr ↦ array.mk 9 (Limbs.flipLow b j)) $$ [i y]
  · iexists 0
    simp only [Limbs.flipLow]
    iframe
    ipureintro
    decide
  wp_for HI
  wp_if_destruct
  · have idx : sint.Z (W64 ↑j) = (j : Int) := by word
    have range : 0 ≤ sint.Z (W64 ↑j) ∧ sint.Z (W64 ↑j) < 9 := by omega
    rw [ite_eq_left range]
    wp_apply readWord y_ptr _ _ range $$ y as y
    rw [ite_eq_left range]
    wp_apply writeWord y_ptr _ _ _ range $$ y as y
    wp_for_post
    iframe
    iexists (j+1)
    rw [show W64 (j : Int) + W64 1 = W64 ((j+1 : Nat) : Int) by word,idx,Int.toNat_natCast]
    simp only [Limbs.flipLow]
    iframe
    ipureintro
    word
  · -- The final XOR flips only the nine bits that belong to the field.
    have hj : j = 8 := by word
    subst j
    wp_apply readWord y_ptr (sint.Z (W64 8)) _ (by decide) $$ y as y
    wp_apply writeWord y_ptr (sint.Z (W64 8)) _ _ (by decide) $$ y as y
    wp_method_call
    wp_auto
    obtain ⟨len,eq⟩ := Limbs.complement_eq b hb hy
    rw [← Limbs.complement]
    wp_apply wp_field_add a (Limbs.complement b) ha len hx (by omega) as %r %hr
    iapply HΦ
    ipureintro
    rwa [eq,← Nat.add_sub_assoc (Nat.le_of_lt hy)] at hr

end
end Perennial
