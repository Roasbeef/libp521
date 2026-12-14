import Verify
import XOnly
import KeyInit

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr
open P521 P521.Spec

theorem packedSEC_len (tag : w8) (pk : List w8) (hp : pk.length = 66) :
    (packedSEC (tag :: pk)).length = 66 := by
  cases pk with
  | nil => contradiction
  | cons b xs => exact hp

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

-- The serializer runs before Go checks the signature receiver.
theorem wp_verify_nil_key (s : Loc) (msg : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (App (Val (s @!! go.GoType.PointerType Signature.ty @!! go!"Verify"))
        (Val #msg)) (Val #Loc.null))
    {{ RET #false; True }} := by
  wp_start
  wp_auto
  wp_apply wp_serialize_x_nil
  wp_if_destruct <;> wp_end

theorem wp_verify_nil_signature (l : Loc) (key : PublicKey) (msg : GoSlice)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗ l ↦ key }}
      (App (App (Val (Loc.null @!! go.GoType.PointerType Signature.ty @!! go!"Verify"))
        (Val #msg)) (Val #l))
    {{ RET #false; l ↦ key }} := by
  wp_start as pk
  wp_auto
  wp_apply wp_serialize_x l key (DFrac.own 1) convert66 $$ [$pk] as %x ⟨pk,_⟩
  iapply HΦ
  iframe

-- Pack the stored SEC key before hashing the challenge.
theorem wp_public_verify (l s : Loc) (tag : w8) (pk sig : List w8)
    (hp : pk.length = 66) (len : sig.length = 132) (msg : GoSlice) (m : List w8)
    (primitive : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 98))
    (convert98 : SliceArraySpec (GF := GF) 98)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ schnorrReady (GF := GF) ∗ l ↦ PublicKey.mk (array.mk 67 (tag :: pk)) ∗
      s ↦ Signature.mk (array.mk 132 sig) ∗ msg ↦* m }}
      (App (App (Val (s @!! go.GoType.PointerType Signature.ty @!! go!"Verify"))
        (Val #msg)) (Val #l))
    {{ RET #(if tag = W8 0 then false else verifyTriple Spec.shake (packedSEC (tag :: pk)) m sig);
      l ↦ PublicKey.mk (array.mk 67 (tag :: pk)) ∗ s ↦ Signature.mk (array.mk 132 sig) ∗ msg ↦* m }} := by
  wp_start as ⟨#ready,key,signature,message⟩
  iunfold schnorrReady at ready
  icases ready with ⟨#pkg,#curve⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ signature
  wp_auto
  wp_apply wp_serialize_x l _ (DFrac.own 1) convert66 $$ [$pkg $key] as %x ⟨key,result⟩
  rw [decide_eq_false hl]
  simp only [List.getElem?_cons_zero,Option.some.injEq]
  split
  · icases result with %h
    rw [h]
    wp_auto
    iapply HΦ
    iframe
  · icases result with ⟨encoded,%h⟩
    wp_auto
    have nz : x ≠ slice.nil := by
      intro he
      rw [he] at h
      exact (by decide : W64 0 ≠ W64 66) h.1
    rw [decide_eq_false nz]
    wp_auto
    ihave #initialized : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
    · iunfold curveReady at curve
      icases curve with ⟨init,_⟩
      iexact init
    iStructNamed signature
    have packedLen := packedSEC_len tag pk hp
    wp_apply convert66 _ _ (DFrac.own 1) packedLen $$ encoded as encoded
    wp_apply wp_shakeProfile
    wp_apply wp_verify (internal.curve.Profile.mk (go!"SHAKE256") (functions crypto.sha3.SumSHAKE256 []))
      Spec.shake (packedSEC (tag :: pk)) sig packedLen len msg m (by rfl) primitive convert98 convert66
      $$ [$curve $message] as message
    iapply HΦ
    iframe
    iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe

end
end Perennial
