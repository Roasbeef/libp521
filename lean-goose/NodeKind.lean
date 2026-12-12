import ChainCode

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.bip32

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.bip32.Assumptions]

theorem wp_isPrivate_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 }}
      (App (Val (Loc.null @!! go.GoType.PointerType ExtendedKey.ty @!! go!"IsPrivate")) (Val #()))
    {{ RET #false; True }} := by
  wp_start
  wp_auto
  wp_end

-- This tests the representation tag and excludes the zero value.
-- The derivation code reduces the scalar before constructing a node.
theorem wp_isPrivate (l : Loc) (k : ExtendedKey) (dq : DFrac)
    [go.IsStrictlyComparable (go.ArrayType 67 go.byte) (GoArray w8 67)] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 ∗ l ↦{dq} k }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"IsPrivate")) (Val #()))
    {{ RET #(decide (k.key'.arr[0]? = some (W8 0) ∧ k.key' ≠ zero_val (GoArray w8 67)));
      l ↦{dq} k }} := by
  wp_start
  ihave %hl := typedPointsto_not_null _ _ _ $$ Hpre
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  iStructNamed Hpre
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
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 67 go.byte) (V := GoArray w8 67) k.key' (zero_val (GoArray w8 67)))
  wp_if_destruct
  · simp only [Hif,_root_.true_and,ne_eq,decide_not]
    iapply HΦ
    iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · simp only [Hif,_root_.false_and,decide_false]
    iapply HΦ
    iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
end
end Perennial
