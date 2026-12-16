import KeyMethods
import PackedPoint

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521 github_com.roasbeef.libp521.schnorr

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
section
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.Assumptions]

theorem wp_serialize_packed_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (Loc.null @!! go.GoType.PointerType PublicKey.ty @!! go!"SerializePacked")) (Val #()))
    {{ RET #slice.nil; True }} := by
  wp_start
  wp_auto
  wp_end

-- Serialization checks the SEC tag before packing the parity bit.
-- A finite point can serialize to an all-zero array of length 66.
theorem wp_serialize_packed (l : Loc) (k : PublicKey) (dq : DFrac)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗ l ↦{dq} k }}
      (App (Val (l @!! go.GoType.PointerType PublicKey.ty @!! go!"SerializePacked")) (Val #()))
    {{ (out : GoSlice), RET #out; l ↦{dq} k ∗
      if k.key'.arr[0]? = some (W8 0) then ⌜out = slice.nil⌝
      else out ↦* packedSEC k.key'.arr ∗ ⌜out.len = W64 66 ∧ out.cap = W64 66⌝ }} := by
  wp_start as pub
  ihave %hl := typedPointsto_not_null _ _ _ $$ pub
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  iStructNamed pub
  ihave %len := array_len _ _ _ _ $$ key
  change (67 : Int) = (k.key'.arr.length : Int) at len
  have inside : 0 < k.key'.arr.length := by omega
  icases array_acc (V := w8) _ 0 _ 67 k.key' k.key'.arr[0] (by decide)
    (List.getElem?_eq_getElem inside) $$ key with ⟨tag,restore⟩
  rw [show sint.Z (W64 0) = 0 by rfl]
  wp_apply IntoValTyped.wp_load (t := go.byte) _ _ _ $$ tag as tag
  ispecialize restore $$ tag
  rw [show (0 : Int).toNat = 0 by rfl,List.set_getElem_self,
    show array.mk 67 k.key'.arr = k.key' by rfl,List.getElem?_eq_getElem inside]
  simp only [Option.some.injEq]
  wp_if_destruct
  · iapply HΦ
    rw [ite_eq_left Hif]
    isplitl
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro; rfl
  wp_apply wp_Pack k.key'.arr (by omega) convert66
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,
      show W64 66 - W64 0 = W64 66 by rfl]
  iapply HΦ
  rw [ite_eq_right Hif]
  isplitl [restore]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  isplitl [buf]
  · iapply owned_bytes _ 66 (array.mk 66 (packedSEC k.key'.arr)) (by decide)
    iexact buf
  ipureintro
  exact ⟨rfl,rfl⟩
end

section
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

theorem wp_serialize_x_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (@! SerializePubKey)) (Val #Loc.null))
    {{ RET #slice.nil; True }} := by
  wp_start
  wp_auto
  wp_apply wp_serialize_packed_nil
  wp_end

theorem wp_serialize_x (l : Loc) (k : PublicKey) (dq : DFrac)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗ l ↦{dq} k }}
      (App (Val (@! SerializePubKey)) (Val #l))
    {{ (out : GoSlice), RET #out; l ↦{dq} k ∗
      if k.key'.arr[0]? = some (W8 0) then ⌜out = slice.nil⌝
      else out ↦* packedSEC k.key'.arr ∗ ⌜out.len = W64 66 ∧ out.cap = W64 66⌝ }} := by
  wp_start as key
  wp_auto
  wp_apply wp_serialize_packed l k dq convert66 $$ [$key] as %s ⟨key,result⟩
  iapply HΦ
  iframe
end

end
end Perennial
