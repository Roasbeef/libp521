import AddGenerator
import PointMul
import Challenge

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 9000000
set_option exponentiation.threshold 2048

set_option maxRecDepth 4000

def negativeTriple (q : Triple) : Triple := ⟨q.x,(p-q.y)%p,q.z⟩

-- Normalize only finite points and compare the full 66-byte encoding.
def nonceMatches (q : Triple) (r : List w8) : Bool :=
  let x := q.x*q.z^(p-2)%p
  let y := q.y*q.z^(p-2)%p
  decide (q.z ≠ 0 ∧ y%2 = 0 ∧ be 66 x = transcriptBytes r)

-- This model uses the complete projective formulas of the Go code.
def verifyTriple (sp : Spec.Profile) (pk m sig : List w8) : Bool :=
  let r := sig.take 66
  let s := wideValue (sig.drop 66)
  if CanLift (wideValue pk) 0 ∧ wideValue r < p ∧ s < n then
    let key := liftTriple (wideValue pk) 0
    let e := Spec.hash sp "schnorr/challenge"
      [transcriptBytes r,transcriptBytes pk,transcriptBytes m]
    nonceMatches ((Triple.accumulate s 105).sum (negativeTriple (key.scanDigits e 130))) r
  else false

-- The mathematical verifier takes the same two byte strings that
-- Go obtains by splitting the signature at byte 66.
theorem verifyTriple_iff (sp : Spec.Profile) (pk m sig : List w8) :
    verifyTriple sp pk m sig = true ↔
      Triple.accepts sp (transcriptBytes pk) (transcriptBytes m)
        (transcriptBytes (sig.take 66)) (transcriptBytes (sig.drop 66)) := by
  unfold verifyTriple
  have both (a : Prop) [Decidable a] (b : Bool) :
      (if a then b else false) = true ↔ a ∧ b = true := by
    split <;> simp_all
  rw [both]
  simp only [nonceMatches,decide_eq_true_eq, _root_.and_assoc]
  unfold CanLift liftTriple negativeTriple rootValue rhsValue Triple.accepts wideValue transcriptBytes
  simp only [Nat.zero_le, _root_.true_and, _root_.and_assoc]

-- This is the return expression of wp_public_verify. A zero tag
-- denotes an uninitialized key. Other tags drop out of the transcript.
theorem public_verify_iff (tag : w8) (pk m sig : List w8) :
    (if tag = W8 0 then false else verifyTriple Spec.shake pk m sig) = true ↔
      tag ≠ W8 0 ∧ Triple.accepts Spec.shake (transcriptBytes pk) (transcriptBytes m)
        (transcriptBytes (sig.take 66)) (transcriptBytes (sig.drop 66)) := by
  split <;> simp_all [verifyTriple_iff]

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_negativeTriple (q : point) (s : Triple) (enc : PointEncodes q s) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (q @!! point.ty @!! go!"neg")) (Val #()))
    {{ (out : point), RET #out; ⌜PointEncodes out (negativeTriple s)⌝ }} := by
  obtain ⟨hx,hy,hz⟩ := enc
  obtain ⟨x,⟨ys⟩,z⟩ := q
  wp_start_folded
  wp_apply wp_point_neg x z ys hy.len hy.small as %out %result
  iapply HΦ
  ipureintro
  obtain ⟨a,b,l,v⟩ := result
  rw [show Limbs.valOf ys = s.y from hy.eq] at v
  exact ⟨a.symm ▸ hx,Encodes.mod _ _ ⟨l,v⟩,b.symm ▸ hz⟩

variable [go.IsStrictlyComparable field.ty field]

theorem wp_verify (pr : github_com.roasbeef.libp521.internal.curve.Profile) (sp : Spec.Profile)
    (pk sig : List w8) (hp : pk.length = 66) (len : sig.length = 132)
    (msg : GoSlice) (m : List w8)
    (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 98))
    (convert98 : SliceArraySpec (GF := GF) 98)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ curveReady (GF := GF) ∗ msg ↦* m }}
      (App (App (App (Val (pr @!! github_com.roasbeef.libp521.internal.curve.Profile.ty @!! go!"Verify"))
        (Val #(array.mk 66 pk))) (Val #msg)) (Val #(array.mk 132 sig)))
    {{ RET #(verifyTriple sp pk m sig); msg ↦* m }} := by
  wp_start as ⟨#ready,message⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_lift pk hp (W8 0) as %key %ok %lifted
  simp only [Lifted,show (W8 0).toNat = 0 by rfl] at lifted
  split at lifted
  case isFalse invalid =>
    obtain ⟨rfl,_⟩ := lifted
    wp_auto
    simp only [verifyTriple]
    rw [ite_eq_right (fun h => invalid h.1)]
    iapply HΦ
    iframe
  rename_i valid
  obtain ⟨rfl,hkey⟩ := lifted
  wp_auto
  let src := slice.mk sig_ptr (W64 132) (W64 132)
  ihave data := slice_array sig_ptr 132 (array.mk 132 sig) (by simp [len]) $$ sig
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  icases (ownSlice_split_all (W64 66) src (DFrac.own 1) sig limit).1 $$ data
    with ⟨left,right⟩
  have ln : (sig.take 66).length = 66 := by simp [len]
  have rn : (sig.drop 66).length = 66 := by simp [len]
  rw [show sint.nat (W64 66) = 66 by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) sig_ptr) (W64 66 - W64 0)
      (W64 132 - W64 0) = slice.slice src w8 (W64 0) (W64 66) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) ln $$ left as left
  wp_apply wp_decode _ ln as %r %ok %parsed

  unfold Parsed at parsed
  split at parsed
  case isFalse badX =>
    obtain ⟨rfl,_⟩ := parsed
    wp_auto
    simp only [verifyTriple]
    rw [ite_eq_right (fun h => badX h.2.1)]
    iapply HΦ
    iframe
  rename_i goodX
  obtain ⟨rfl,_⟩ := parsed
  wp_auto
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) sig_ptr) (W64 132 - W64 66)
      (W64 132 - W64 66) = slice.slice src w8 (W64 66) (W64 132) by rfl]
  wp_apply convert66 _ _ (DFrac.own 1) rn $$ right as right
  wp_apply wp_parseScalar _ rn as %z %ok %response
  unfold Parsed at response
  split at response
  case isFalse badZ =>
    obtain ⟨rfl,_⟩ := response
    wp_auto
    simp only [verifyTriple]
    rw [ite_eq_right (fun h => badZ h.2.2)]
    iapply HΦ
    iframe
  rename_i goodZ
  obtain ⟨rfl,zlen,zval⟩ := response
  wp_auto

  simp only [verifyTriple]
  rw [ite_eq_left ⟨valid,goodX,goodZ⟩]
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
  wp_method_call
  wp_auto
  wp_apply wp_isInfinity q
  let challengeValue := Spec.hash sp "schnorr/challenge"
    [transcriptBytes (sig.take 66),transcriptBytes pk,transcriptBytes m]
  let model := (Triple.accumulate (wideValue (sig.drop 66)) 105).sum
    (negativeTriple ((liftTriple (wideValue pk) 0).scanDigits challengeValue 130))
  rw [show (Triple.accumulate (wideValue (sig.drop 66)) 105).sum
    (negativeTriple ((liftTriple (wideValue pk) 0).scanDigits challengeValue 130)) = model by rfl]
  rw [zval, he.2] at hq
  change PointEncodes q model at hq
  obtain ⟨hx,hy,hz⟩ := hq
  have zero : Encodes (zero_val field) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
  wp_if_destruct
  · have infinity := (hz.equal zero).mp Hif
    simp only [nonceMatches,infinity,ne_eq,not_true_eq_false,_root_.false_and,decide_false]
    iapply HΦ
    iframe
  have finite := mt (hz.equal zero).mpr Hif
  wp_method_call
  wp_auto
  obtain ⟨⟨xs⟩,⟨ys⟩,⟨zs⟩⟩ := q
  wp_apply wp_point_affine xs ys zs hx.len hy.len hz.len hx.small hy.small hz.small
    as %xv %yv %values
  obtain ⟨xl,yl,xval,yval⟩ := values
  obtain ⟨xw⟩ := xv
  obtain ⟨yw⟩ := yv
  wp_apply readWord y_ptr _ yw (by decide) $$ y as y
  have ex : Limbs.valOf xs = model.x := hx.eq
  have ey : Limbs.valOf ys = model.y := hy.eq
  have ez : Limbs.valOf zs = model.z := hz.eq
  rw [ex,ez] at xval
  rw [ey,ez] at yval
  -- The low bit of the least significant limb determines affine parity.
  have low := lowBit _ _ (Encodes.mod _ _ ⟨yl,yval⟩)
  wp_if_destruct
  · rw [Hif] at low
    have even : model.y * model.z^(p-2)%p%2 = 0 := low.symm
    wp_method_call
    wp_auto
    haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
      (t := go.ArrayType 66 go.byte) (V := GoArray w8 66)
      (array.mk 66 (bigBytes xw)) (array.mk 66 (sig.take 66)))
    wp_apply wp_field_bytes xw xl
    have eq : array.mk 66 (bigBytes xw) = array.mk 66 (sig.take 66) ↔
        be 66 (model.x * model.z^(p-2)%p) = transcriptBytes (sig.take 66) := by
      rw [← xval, ← bigBytes_eq xw xl]
      constructor
      · intro h
        exact congrArg (fun v : GoArray w8 66 => transcriptBytes v.arr) h
      · intro h
        have h' := congrArg (fun a : Array UInt8 => a.toList.map UInt8.toBitVec) h
        simp [transcriptBytes,Function.comp_def] at h'
        rw [h']
    simp only [nonceMatches,and_iff_right finite,even,_root_.true_and,eq]
    iapply HΦ
    iframe
  · have odd : model.y * model.z^(p-2)%p%2 ≠ 0 := by
      rw [← low]
      simp only [W8,uint.Z,BitVec.toNat_and,show (W64 1).toNat = 2^1-1 by decide,
        Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofInt]
      have nz : (yw[0]?.getD (W64 0) &&& W64 1).toNat ≠ 0 :=
        fun h => Hif (BitVec.eq_of_toNat_eq h)
      simp only [BitVec.toNat_and,show (W64 1).toNat = 2^1-1 by decide,
        Nat.and_two_pow_sub_one_eq_mod] at nz
      omega
    simp only [nonceMatches,odd,_root_.false_and,_root_.and_false,decide_false]
    iapply HΦ
    iframe

end
end Perennial
