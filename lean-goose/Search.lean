import SearchCode
import Perennial.Proof.slices.Base

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {V : Type} [DecidableEq V] [ZeroVal V] [TypedPointsto (GF := GF) V] {E : go.GoType}
variable [IntoValTyped (GF := GF) V E] [go.IsStrictlyComparable E V]
variable {S : go.GoType} [S ↓u go.SliceType E]
variable [FuncUnfold slices.Index' [S,E] (slices.Index.impl S E)]

-- The first match determines the local signer slot even if the
-- roster contains another copy of the same key later on.
theorem wp_slice_index (s : GoSlice) (dq : DFrac) (xs : List V) (v : V) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.slices ∗ s ↦*{dq} xs }}
      (App (App (Val #(functions slices.Index' [S,E])) (Val #s)) (Val #v))
    {{ (i : w64), RET #i; s ↦*{dq} xs ∗
      ⌜(sint.Z i = -1 ∧ v ∉ xs) ∨
        (0 ≤ sint.Z i ∧ xs[(sint.Z i).toNat]? = some v ∧
        ∀ j : Nat, j < (sint.Z i).toNat → xs[j]? ≠ some v)⌝ }} := by
  wp_start as data
  wp_auto
  ihave %dims := ownSlice_len $$ data
  rename_i slot
  irename : (slot ↦ zero_val w64 : IProp GF) => cursor
  -- Every element before the current position has already failed
  -- the comparison. The loop reads the slice without changing it.
  ihave IH : iprop(∃ (n k : w64),
      "i" ∷ i_ptr ↦ n ∗ "cursor" ∷ slot ↦ k ∗
      "%range" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z s.len⌝ ∗
      "%seen" ∷ ⌜∀ j : Nat, j < (sint.Z n).toNat → xs[j]? ≠ some v⌝) $$ [i cursor]
  · iexists _, _
    iframe
    ipureintro
    exact ⟨⟨by word,by word⟩,fun _ bad => by simp at bad⟩
  wp_for IH
  wp_if_destruct
  · have within : (sint.Z n).toNat < xs.length := by word
    let x := xs[(sint.Z n).toNat]
    have atIndex : xs[(sint.Z n).toNat]? = some x := List.getElem?_eq_getElem within
    have good : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z s.len := ⟨range.1,Hif⟩
    haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable (t := E) (V := V) v x)
    simp only [ite_eq_left good]
    wp_apply wp_load_slice_index s _ xs dq x range.1 $$ [data] as data
    · iframe; ipureintro; exact atIndex
    simp only [ite_eq_left good]
    wp_apply wp_load_slice_index s _ xs dq x range.1 $$ [data] as data
    · iframe; ipureintro; exact atIndex
    wp_if_destruct
    · wp_for_post
      iapply HΦ
      iframe
      ipureintro
      exact Or.inr ⟨range.1,by rw [Hif]; exact atIndex,seen⟩
    · wp_for_post
      iframe
      iexists _, _
      iframe
      ipureintro
      refine ⟨⟨by word,by word⟩,?_⟩
      intro j earlier
      by_cases old : j < (sint.Z n).toNat
      · exact seen j old
      have eq : j = (sint.Z n).toNat := by word
      rw [eq,atIndex]
      exact fun e => Hif (Option.some.inj e).symm
  · iapply HΦ
    iframe
    ipureintro
    left
    refine ⟨by word,?_⟩
    intro mem
    obtain ⟨j,hj,hv⟩ := List.getElem_of_mem mem
    exact seen j (by word) (by rw [List.getElem?_eq_getElem hj,hv])

variable [FuncUnfold slices.Contains [S,E] (slices.Contains.impl S E)]

-- Contains uses the sign of the returned index, including -1 for
-- an empty slice. No equality test occurs after Index returns.
theorem wp_slice_contains (s : GoSlice) (dq : DFrac) (xs : List V) (v : V) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.slices ∗ s ↦*{dq} xs }}
      (App (App (Val #(functions slices.Contains [S,E])) (Val #s)) (Val #v))
    {{ RET #(decide (v ∈ xs)); s ↦*{dq} xs }} := by
  wp_start as data
  wp_auto
  wp_apply wp_slice_index (S := S) (E := E) s dq xs v $$ [$data] as %i ⟨data,%result⟩
  rcases result with ⟨negative,missing⟩ | ⟨positive,atIndex,_⟩
  · rw [decide_eq_false missing]
    rw [decide_eq_false (show ¬sint.Z (W64 0) ≤ sint.Z i by word)]
    iapply HΦ
    iframe
  · rw [decide_eq_true (List.mem_of_getElem? atIndex)]
    rw [decide_eq_true (show sint.Z (W64 0) ≤ sint.Z i from positive)]
    iapply HΦ
    iframe

end
end Perennial
