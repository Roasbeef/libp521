import Verify
import Partial
import PointEqual

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

-- Each compressed point contributes an x coordinate and a prefix.
-- Subtracting two in byte arithmetic leaves only 02 and 03 valid.
def encodedPoint (tag : w8) (xs : List w8) : Option Triple :=
  let x := wideValue xs
  let parity := (tag - W8 2).toNat
  if CanLift x parity then some (liftTriple x parity) else none

def partialEquation (key a c : Option Triple) (z b e w : Nat) (odd : w64) : Bool :=
  match key, a, c with
  | some p, some u, some v =>
    let r := u.sum (v.scanDigits b 130)
    let signedR := if odd = 0 then r else negativeTriple r
    let lhs := Triple.accumulate z 105
    let rhs := signedR.sum (p.scanDigits (e*w%n) 130)
    decide (Triple.mul lhs.x rhs.z = Triple.mul rhs.x lhs.z ∧
      Triple.mul lhs.y rhs.z = Triple.mul rhs.y lhs.z)
  | _, _, _ => false

variable [GooseExts]

private theorem parsed_point {tag : w8} {xs : List w8} {q : point} {ok : Bool}
    (h : Lifted (wideValue xs) (tag - W8 2).toNat q ok) :
    match encodedPoint tag xs with
    | some t => ok = true ∧ PointEncodes q t
    | none => ok = false := by
  by_cases valid : CanLift (wideValue xs) (tag - W8 2).toNat
  · simp only [encodedPoint,ite_eq_left valid]
    unfold Lifted at h
    simp only [CanLift] at valid
    simp only [ite_eq_left valid] at h
    exact h
  · simp only [encodedPoint,ite_eq_right valid]
    unfold Lifted at h
    simp only [CanLift] at valid
    simp only [ite_eq_right valid] at h
    exact h.1

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

-- Keep the result abstract during WP reduction so Lean needn't unfold
-- 105 fixed-base windows while matching the caller's postcondition.
private theorem wp_compare (a b : point) (s t : Triple)
    (ha : PointEncodes a s) (hb : PointEncodes b t) (result : Bool)
    (eq : result = decide (Triple.mul s.x t.z = Triple.mul t.x s.z ∧
      Triple.mul s.y t.z = Triple.mul t.y s.z)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! point.ty @!! go!"equal")) (Val #b))
    {{ RET #result; True }} := by
  subst result
  exact wp_point_equal a b s t ha hb

theorem wp_checkPartial (g : SigningGroup) (i : w64) (z : GoArray w64 9) (t : round)
    (kt atag ct : w8) (kx ax cx : List w8)
    (kl : kx.length = 66) (al : ax.length = 66) (cl : cx.length = 66)
    (keys : List (GoArray w8 67)) (weights : List (GoArray w64 9)) (dq : DFrac)
    (w : GoArray w64 9) (lo : 0 ≤ sint.Z i)
    (keySlot : keys[(sint.Z i).toNat]? = some (array.mk 67 (kt :: kx)))
    (weightSlot : weights[(sint.Z i).toNat]? = some w)
    (hz : CanonicalScalar z) (hw : CanonicalScalar w)
    (hb : CanonicalScalar t.b') (he : CanonicalScalar t.e')
    (bit : t.odd' = 0 ∨ t.odd' = 1) (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ curveReady (GF := GF) ∗ g.keys' ↦*{dq} keys ∗ g.weights' ↦*{dq} weights }}
      (App (App (App (App (Val (g @!! SigningGroup.ty @!! go!"checkPartial")) (Val #i))
        (Val #(PublicNonce.mk (array.mk 67 (atag :: ax)) (array.mk 67 (ct :: cx)))))
        (Val #z)) (Val #t))
    {{ RET #(partialEquation (encodedPoint kt kx) (encodedPoint atag ax) (encodedPoint ct cx)
        (decodeWords z) (decodeWords t.b') (decodeWords t.e') (decodeWords w) t.odd');
      g.keys' ↦*{dq} keys ∗ g.weights' ↦*{dq} weights }} := by
  wp_start as ⟨#ready,roster,coeffs⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  iStructNamed g
  ihave %dims := ownSlice_len _ _ _ $$ roster
  have eq : keys.length = (sint.Z g.keys'.len).toNat := dims.1
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp keySlot
  have hi : sint.Z i < sint.Z g.keys'.len := by omega
  rw [ite_eq_left (And.intro lo hi)]
  wp_apply wp_load_slice_index g.keys' _ keys dq (array.mk 67 (kt :: kx)) lo
    $$ [roster] as roster
  · iframe
    ipureintro
    exact keySlot
  wp_apply wp_parsePoint kt kx kl convert66 as %key %ok %hk
  iStructNamed n
  wp_apply wp_parsePoint atag ax al convert66 as %a %first %ha
  wp_apply wp_parsePoint ct cx cl convert66 as %c %second %hc

  -- Go parses all three points before it checks the first success bit.
  have hpk := parsed_point (tag := kt) (xs := kx) hk
  cases h : encodedPoint kt kx
  · rw [h] at hpk
    have fail : ok = false := hpk
    subst ok
    wp_auto
    simp only [partialEquation]
    iapply HΦ
    iframe
  rename_i pk
  rw [h] at hpk
  obtain ⟨rfl,hpk⟩ := hpk
  have hu := parsed_point (tag := atag) (xs := ax) ha
  cases h : encodedPoint atag ax
  · rw [h] at hu
    have fail : first = false := hu
    subst first
    wp_auto
    simp only [partialEquation]
    iapply HΦ
    iframe
  rename_i u
  rw [h] at hu
  obtain ⟨rfl,hu⟩ := hu
  have hv := parsed_point (tag := ct) (xs := cx) hc
  cases h : encodedPoint ct cx
  · rw [h] at hv
    have fail : second = false := hv
    subst second
    wp_auto
    simp only [partialEquation]
    iapply HΦ
    iframe
  rename_i v
  rw [h] at hv
  obtain ⟨rfl,hv⟩ := hv
  wp_auto
  iStructNamed t

  -- Apply the aggregate nonce sign to the entire nonce contribution.
  have limit : n < 2^521 := by decide
  wp_method_call
  wp_auto
  wp_apply wp_point_mul c v t.b'.arr hv hb.1 (Nat.lt_trans hb.2 limit) as %bc %hbc
  wp_method_call
  wp_auto
  wp_apply wp_point_add a bc _ _ hu hbc as %r %hr
  wp_method_call
  wp_auto
  wp_apply wp_negativeTriple r _ hr as %neg %hneg
  wp_method_call
  wp_auto
  have rwid : pointWidth r := ⟨hr.1.len,hr.2.1.len,hr.2.2.len⟩
  have nwid : pointWidth neg := ⟨hneg.1.len,hneg.2.1.len,hneg.2.2.len⟩
  wp_apply wp_point_choose r neg t.odd' rwid nwid bit
  let R := u.sum (v.scanDigits (decodeWords t.b') 130)
  have signed : PointEncodes (if t.odd' = 0 then r else neg)
      (if t.odd' = 0 then R else negativeTriple R) := by
    split
    · exact hr
    · exact hneg

  -- The key weight already accounts for the aggregate key sign.
  ihave %wdims := ownSlice_len _ _ _ $$ coeffs
  have weq : weights.length = (sint.Z g.weights'.len).toNat := wdims.1
  obtain ⟨wbound,_⟩ := List.getElem?_eq_some_iff.mp weightSlot
  have whi : sint.Z i < sint.Z g.weights'.len := by omega
  rw [ite_eq_left (And.intro lo whi)]
  wp_apply wp_load_slice_index g.weights' _ weights dq w lo $$ [coeffs] as coeffs
  · iframe
    ipureintro
    exact weightSlot
  wp_method_call
  wp_auto
  wp_apply wp_scalar_mul t.e'.arr w.arr he.1 hw.1 he.2 hw.2 as %ew %hew
  have elt : decodeWords ew < 2^521 := by
    rw [hew.2]
    exact Nat.lt_trans (Nat.mod_lt _ (by decide)) limit
  wp_method_call
  wp_auto
  wp_apply wp_point_mul key pk ew.arr hpk hew.1 elt as %term %hterm
  have prod : decodeWords (array.mk 9 ew.arr) = decodeWords t.e' * decodeWords w % n := hew.2
  rw [prod] at hterm
  wp_method_call
  wp_auto
  wp_apply wp_point_add _ term _ _ signed hterm as %rhs %hrhs
  wp_apply wp_mulBase_ready z.arr hz.1 $$ ready as %lhs %hlhs
  let result := partialEquation (some pk) (some u) (some v)
    (decodeWords z) (decodeWords t.b') (decodeWords t.e') (decodeWords w) t.odd'
  wp_apply wp_compare lhs rhs _ _ hlhs hrhs result rfl
  iapply HΦ
  iframe

end
end Perennial
