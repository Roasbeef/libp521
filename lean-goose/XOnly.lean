import KeyMethods

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521 github_com.roasbeef.libp521.schnorr

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

theorem wp_serialize_x_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (@! SerializePubKey)) (Val #Loc.null))
    {{ RET #slice.nil; True }} := by
  wp_start
  wp_auto
  wp_end

-- Serialization checks the zero tag and otherwise drops one byte.
-- Checking that the original point was valid belongs to the parser.
theorem wp_serialize_x (l : Loc) (k : PublicKey) (dq : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗ l ↦{dq} k }}
      (App (Val (@! SerializePubKey)) (Val #l))
    {{ (out : GoSlice), RET #out; l ↦{dq} k ∗
      if k.key'.arr[0]? = some (W8 0) then ⌜out = slice.nil⌝
      else out ↦* k.key'.arr.tail ∗ ⌜out.len = W64 66 ∧ out.cap = W64 66⌝ }} := by
  wp_start as key
  ihave %hl := typedPointsto_not_null _ _ _ $$ key
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  wp_method_call
  wp_apply IntoValTyped.wp_load (t := PublicKey.ty) _ _ _ $$ key as key
  wp_apply wp_public_bytes k as %b ⟨data,%dims⟩

  ihave %len := ownSlice_len _ _ _ $$ data
  rw [dims.1] at len
  have width : k.key'.arr.length = 67 := len.1
  obtain ⟨tag,x,bytes⟩ := List.exists_cons_of_ne_nil
    (show k.key'.arr ≠ [] from by intro h; simp [h] at width)
  rw [bytes,dims.1]
  simp only [show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z (W64 67) by decide]
  wp_apply wp_load_slice_index b (sint.Z (W64 0)) (tag :: x) (DFrac.own 1) tag
    (by decide) $$ [data] as data
  · iframe; ipureintro; rfl
  wp_if_destruct
  · iapply HΦ
    iframe
    simp
    itrivial
  · rw [dims.1,dims.2]
    rw [ite_eq_left (by decide)]
    wp_auto
    have limit : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z b.len := by
      rw [dims.1]
      decide
    icases (ownSlice_split_all (W64 1) b (DFrac.own 1) (tag :: x) limit).1 $$ data
      with ⟨-,tail⟩
    iapply HΦ
    simp only [List.getElem?_cons_zero,Option.some.injEq,ite_eq_right Hif,List.tail_cons]
    rw [dims.1]
    iframe
    ipureintro
    simp [slice.slice,dims.2]

end
end Perennial
