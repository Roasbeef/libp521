import PackedPoint
import ParseScalar
import Initialize

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

-- The signer must supply a nonzero scalar and select the slot that
-- holds its packed key. All other inputs fail before expansion.
theorem wp_start_rejected (g : SigningGroup) (i : w64) (bs : List w8)
    (fresh : GoArray w8 32) (early : Bool) (len : bs.length = 66)
    (roster : List (GoArray w8 66)) (dq : DFrac)
    (bad : wideValue bs < n → wideValue bs ≠ 0 → 0 ≤ sint.Z i →
      ∀ pk, roster[(sint.Z i).toNat]? = some pk →
        ¬Packed (Triple.accumulate (wideValue bs) 105) pk true)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]
    [go.IsStrictlyComparable scalar.ty scalar] :
    {{ curveReady (GF := GF) ∗ g.keys' ↦*{dq} roster }}
      (App (App (App (App (Val (g @!! SigningGroup.ty @!! go!"Start")) (Val #i))
        (Val #(array.mk 66 bs))) (Val #fresh)) (Val #early))
    {{ RET (PairV (PairV #(zero_val PublicNonce) #func.nil) #false); g.keys' ↦*{dq} roster }} := by
  wp_start as ⟨#ready,items⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_parseScalar bs len as %d %ok %parsed
  unfold Parsed at parsed
  split at parsed
  · rename_i small
    obtain ⟨rfl,size,value⟩ := parsed
    have le : n < p := by decide
    have hd : Encodes d (wideValue bs) :=
      ⟨size,show decodeWords d < p from value.symm ▸ Nat.lt_trans small le,value⟩
    have zero : Encodes (zero_val scalar) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
    haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
      (t := scalar.ty) (V := scalar) d (zero_val scalar))
    wp_auto
    iStructNamed g
    wp_if_destruct
    · wp_end
    have nz := mt (hd.equal zero).mpr Hif
    wp_if_destruct
    · wp_end
    wp_if_destruct
    · wp_end
    have lo : 0 ≤ sint.Z i := by word
    have hi : sint.Z i < sint.Z g.keys'.len := by word
    obtain ⟨ds⟩ := d
    wp_apply wp_mulBase_ready ds size $$ ready as %q %hq
    wp_apply wp_packed q _ hq convert66 as %pk %valid %packed
    cases valid
    · wp_auto
      wp_end
    wp_auto
    rw [ite_eq_left (And.intro lo hi)]
    ihave %dims := ownSlice_len _ _ _ $$ items
    have eq : roster.length = (sint.Z g.keys'.len).toNat := dims.1
    have inside : (sint.Z i).toNat < roster.length := by omega
    have atSlot := List.getElem?_eq_getElem inside
    let expected := roster[(sint.Z i).toNat]
    -- The successful encoding branch would contradict the roster
    -- hypothesis if these 66 bytes were equal.
    have different : pk ≠ expected := by
      intro same
      apply bad small nz lo _ atSlot
      rw [← value]
      rw [same] at packed
      exact packed
    haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
      (t := go.ArrayType 66 go.byte) (V := GoArray w8 66) pk expected)
    wp_apply wp_load_slice_index g.keys' _ roster dq expected lo $$ [items] as items
    · iframe
      ipureintro
      exact atSlot
    rw [decide_eq_false different]
    wp_auto
    wp_end
  · obtain ⟨rfl,_⟩ := parsed
    wp_auto
    wp_end

end
end Perennial
