import Verify
import PointEqual

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 9000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 6500

-- The response uses the original signs of the public key and nonce.
-- Comparing against a finite R - T excludes the zero nonce.
def preCheck (key nonce : Triple) (z e : Nat) : Bool :=
  if nonce.z = 0 then false else
    let lhs := (Triple.accumulate z 105).sum (negativeTriple (key.scanDigits e 130))
    decide (Triple.mul lhs.x nonce.z = Triple.mul nonce.x lhs.z ∧
      Triple.mul lhs.y nonce.z = Triple.mul nonce.y lhs.z)

def preVerifyTriple (sp : Spec.Profile) (pk m adaptor pre : List w8) : Bool :=
  let x := wideValue pk
  let y := wideValue adaptor
  let r := wideValue (pre.take 66)
  let z := wideValue (pre.drop 66)
  if CanLift (x % 2^527) (x / 2^527) ∧ CanLift (y % 2^527) (y / 2^527) ∧
      CanLift (r % 2^527) (r / 2^527) ∧ z < n then
    let key := liftTriple (x % 2^527) (x / 2^527)
    let t := liftTriple (y % 2^527) (y / 2^527)
    let commitment := liftTriple (r % 2^527) (r / 2^527)
    let e := Spec.hash sp "schnorr/challenge"
      [transcriptBytes (pre.take 66),transcriptBytes pk,transcriptBytes m]
    preCheck key (commitment.sum (negativeTriple t)) z e
  else false

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

variable [go.IsStrictlyComparable field.ty field]

-- Abstract the comparison so that the WP step does not reduce the
-- fixed-base multiplication while matching the return value.
private theorem wp_preCheck (a b : point) (key nonce : Triple) (z e : Nat)
    (ha : PointEncodes a ((Triple.accumulate z 105).sum (negativeTriple (key.scanDigits e 130))))
    (hb : PointEncodes b nonce) (finite : nonce.z ≠ 0) (result : Bool)
    (eq : result = preCheck key nonce z e) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (a @!! point.ty @!! go!"equal")) (Val #b))
    {{ RET #result; True }} := by
  rw [eq,preCheck,ite_eq_right finite]
  exact wp_point_equal a b _ _ ha hb

theorem wp_preVerify (pr : github_com.roasbeef.libp521.internal.curve.Profile) (sp : Spec.Profile)
    (pk adaptor pre : List w8) (hp : pk.length = 66) (ha : adaptor.length = 66)
    (len : pre.length = 132) (msg : GoSlice) (m : List w8)
    (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 98))
    (convert98 : SliceArraySpec (GF := GF) 98)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ curveReady (GF := GF) ∗ msg ↦* m }}
      (App (App (App (App (Val (pr @!! github_com.roasbeef.libp521.internal.curve.Profile.ty @!! go!"PreVerify"))
        (Val #(array.mk 66 pk))) (Val #msg)) (Val #(array.mk 66 adaptor))) (Val #(array.mk 132 pre)))
    {{ RET #(preVerifyTriple sp pk m adaptor pre); msg ↦* m }} := by
  wp_start as ⟨#ready,message⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_parsePacked pk hp convert66 as %key %ok %lifted
  simp only [Lifted] at lifted
  split at lifted
  case isFalse invalid =>
    obtain ⟨rfl,_⟩ := lifted
    wp_auto
    simp only [preVerifyTriple]
    rw [ite_eq_right (fun h => invalid h.1)]
    iapply HΦ
    iframe
  rename_i valid
  obtain ⟨rfl,hkey⟩ := lifted
  wp_auto
  wp_apply wp_parsePacked adaptor ha convert66 as %adpt %ok %lifted
  simp only [Lifted] at lifted
  split at lifted
  case isFalse invalid =>
    obtain ⟨rfl,_⟩ := lifted
    wp_auto
    simp only [preVerifyTriple]
    rw [ite_eq_right (fun h => invalid h.2.1)]
    iapply HΦ
    iframe
  rename_i validT
  obtain ⟨rfl,hadpt⟩ := lifted
  wp_auto
  let src := slice.mk pre_ptr (W64 132) (W64 132)
  ihave data := slice_array pre_ptr 132 (array.mk 132 pre) (by simp [len]) $$ pre
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  icases (ownSlice_split_all (W64 66) src (DFrac.own 1) pre limit).1 $$ data
    with ⟨left,right⟩
  have ln : (pre.take 66).length = 66 := by simp [len]
  have rn : (pre.drop 66).length = 66 := by simp [len]
  rw [show sint.nat (W64 66) = 66 by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) pre_ptr) (W64 66 - W64 0)
      (W64 132 - W64 0) = slice.slice src w8 (W64 0) (W64 66) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) ln $$ left as left
  wp_apply wp_parsePacked _ ln convert66 as %commitment %ok %lifted
  simp only [Lifted] at lifted
  split at lifted
  case isFalse invalid =>
    obtain ⟨rfl,_⟩ := lifted
    wp_auto
    simp only [preVerifyTriple]
    rw [ite_eq_right (fun h => invalid h.2.2.1)]
    iapply HΦ
    iframe
  rename_i validR
  obtain ⟨rfl,hcommitment⟩ := lifted
  wp_auto
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) pre_ptr) (W64 132 - W64 66)
      (W64 132 - W64 66) = slice.slice src w8 (W64 66) (W64 132) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) rn $$ right as right
  wp_apply wp_parseScalar _ rn as %z %ok %response
  unfold Parsed at response
  split at response
  case isFalse badZ =>
    obtain ⟨rfl,_⟩ := response
    wp_auto
    simp only [preVerifyTriple]
    rw [ite_eq_right (fun h => badZ h.2.2.2)]
    iapply HΦ
    iframe
  rename_i goodZ
  obtain ⟨rfl,zlen,zval⟩ := response
  wp_auto

  simp only [preVerifyTriple]
  rw [ite_eq_left ⟨valid,validT,validR,goodZ⟩]
  change PointEncodes key (liftTriple (wideValue pk % 2^527) (wideValue pk / 2^527)) at hkey
  change PointEncodes adpt (liftTriple (wideValue adaptor % 2^527) (wideValue adaptor / 2^527)) at hadpt
  change PointEncodes commitment (liftTriple (wideValue (pre.take 66) % 2^527)
    (wideValue (pre.take 66) / 2^527)) at hcommitment
  wp_method_call
  wp_auto
  wp_apply wp_negativeTriple adpt _ hadpt as %neg %hneg
  wp_method_call
  wp_auto
  wp_apply wp_point_add commitment neg _ _ hcommitment hneg as %nonce %hnonce
  wp_method_call
  wp_auto
  wp_apply wp_isInfinity nonce
  have zero : Encodes (zero_val field) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
  have inf := hnonce.2.2.equal zero
  wp_if_destruct
  · rw [preCheck,ite_eq_left (inf.mp Hif)]
    iapply HΦ
    iframe
  have finite := mt inf.mpr Hif
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) pre_ptr) (W64 66 - W64 0)
      (W64 132 - W64 0) = slice.slice src w8 (W64 0) (W64 66) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) ln $$ left as left
  wp_method_call
  wp_auto
  -- The two multiplication routines use different window sizes. Both
  -- consume canonical scalars after the challenge reduction.
  wp_apply wp_challenge pr sp _ pk ln hp msg m hid primitive convert98
    $$ [$message] as %e ⟨message,%he⟩
  have small : decodeWords e < 2^521 := by
    rw [he.2]
    exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < n)) (by decide)
  obtain ⟨ew⟩ := e
  wp_method_call
  wp_auto
  wp_apply wp_point_mul key _ ew hkey he.1 small as %u %hu
  wp_apply wp_negativeTriple u _ hu as %v %hv
  obtain ⟨zw⟩ := z
  wp_apply wp_mulBase_ready zw zlen $$ ready as %t %ht
  wp_apply wp_point_add t v _ _ ht hv as %q %hq
  rw [zval,he.2] at hq
  let result := preVerifyTriple sp pk m adaptor pre
  have eq : result = preCheck (liftTriple (wideValue pk % 2^527) (wideValue pk / 2^527))
      ((liftTriple (wideValue (pre.take 66) % 2^527) (wideValue (pre.take 66) / 2^527)).sum
        (negativeTriple (liftTriple (wideValue adaptor % 2^527) (wideValue adaptor / 2^527))))
      (wideValue (pre.drop 66)) (Spec.hash sp "schnorr/challenge"
        [transcriptBytes (pre.take 66),transcriptBytes pk,transcriptBytes m]) := by
    simp only [result,preVerifyTriple]
    rw [ite_eq_left ⟨valid,validT,validR,goodZ⟩]
  wp_apply wp_preCheck q nonce _ _ _ _ hq hnonce finite result eq
  rw [eq]
  iapply HΦ
  iframe

end
end Perennial
