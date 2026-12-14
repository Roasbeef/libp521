import PublicWire
import HDWire

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.bip32
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.bip32.Assumptions]

variable [go.IsStrictlyComparable (go.ArrayType 67 go.byte) (GoArray w8 67)]
variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]

-- Both private branches preserve the parent. A normal derivation
-- needs the compressed point, while a hardened derivation uses the
-- original scalar bytes and never computes the point.
theorem wp_private_step (l : Loc) (i : w32) (bs : List w8) (len : bs.length = 66)
    (live : transcriptBytes bs ≠ Array.replicate 66 (0 : UInt8))
    (cc : GoArray w8 64) (width : cc.arr.length = 64)
    (normal : i.toNat < 2^31 → (wideValue bs < n ∧ wideValue bs ≠ 0) ∧
      (Triple.accumulate (wideValue bs) 105).z ≠ 0)
    (primitive : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      shake.expand (W64 162))
    (convert64 : SliceArraySpec (GF := GF) 64)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (convert98 : SliceArraySpec (GF := GF) 98) :
    let parent := ExtendedKey.mk (array.mk 67 (W8 0 :: bs)) cc
    let trace := Triple.privateTrace shake (transcriptBytes bs) (transcriptBytes cc.arr) i.toNat
    {{ bip32Ready (GF := GF) ∗ l ↦ parent }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"Derive")) (Val #i))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      l ↦ parent ∗ ∃ chain : GoArray w8 64,
        (⌜trace none⌝ ∗ (parseFailure r err (go!"invalid private scalar") ∨
          parseFailure r err (go!"invalid zero private key"))) ∨
        (∃ d : GoArray w8 66, ⌜trace (some (transcriptBytes d.arr,transcriptBytes chain.arr))⌝ ∗
          r ↦ ExtendedKey.mk (array.mk 67 (W8 0 :: d.arr)) chain ∗ ⌜err = interface.nil⌝) }} := by
  intro parent trace
  unfold parent trace
  wp_start_folded as ⟨#ready,node⟩
  have nz : array.mk 67 (W8 0 :: bs) ≠ zero_val (GoArray w8 67) := by
    intro eq
    have tail := congrArg (fun a : GoArray w8 67 => a.arr.tail) eq
    change bs = List.replicate 66 (W8 0) at tail
    apply live
    rw [tail]
    exact (zero_wire (array.mk 66 (List.replicate 66 (W8 0)))).mpr rfl
  by_cases hi : 2^31 ≤ i.toNat
  · wp_apply wp_derive_hardened l i hi (W8 0) rfl bs len nz cc width primitive
      convert64 convert66 convert98 $$ [$ready $node] as %r %err ⟨node,%t,%chain,%wire,res⟩
    iapply HΦ
    iframe
    iexists chain
    have path : Triple.privateInput (transcriptBytes bs) i.toNat "hd/hardened" (transcriptBytes bs) :=
      by rw [Triple.privateInput,ite_eq_left hi]; exact ⟨rfl,rfl⟩
    iapply private_child_trace shake bs (transcriptBytes cc.arr) i.toNat _ _ t.arr chain r err path (by simpa only [ite_eq_left hi] using wire)
    iexact res
  have lo := Nat.lt_of_not_ge hi
  wp_apply wp_derive_normal l i lo (W8 0) bs len nz cc width primitive
    convert64 convert66 convert98 $$ [$ready $node] as %r %err ⟨node,%pk,%ok,%input,rest⟩
  obtain ⟨valid,finite⟩ := normal lo
  obtain ⟨success,path⟩ := normal_input bs i.toNat lo pk ok input valid finite
  rw [success,ite_eq_left rfl]
  icases rest with ⟨%t,%chain,%wire,res⟩
  iapply HΦ
  iframe
  iexists chain
  iapply private_child_trace shake bs (transcriptBytes cc.arr) i.toNat _ _ t.arr chain r err path (by simpa only [ite_eq_right hi] using wire)
  iexact res

-- Public parents reject a hardened index before expansion. For
-- normal indices the transcript packs the original parity bit.
theorem wp_public_step (l : Loc) (i : w32) (tag : w8) (pub : tag ≠ W8 0)
    (bs : List w8) (len : bs.length = 66) (cc : GoArray w8 64) (width : cc.arr.length = 64)
    (primitive : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      shake.expand (W64 162))
    (convert64 : SliceArraySpec (GF := GF) 64)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (convert98 : SliceArraySpec (GF := GF) 98) :
    let parent := ExtendedKey.mk (array.mk 67 (tag :: bs)) cc
    let trace := Triple.publicTrace shake (UInt8.ofBitVec tag) (transcriptBytes bs)
      (transcriptBytes cc.arr) i.toNat
    {{ bip32Ready (GF := GF) ∗ l ↦ parent }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"Derive")) (Val #i))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      l ↦ parent ∗
      if i.toNat < 2^31 then ∃ chain : GoArray w8 64,
        (⌜trace none⌝ ∗ parseFailure r err (go!"invalid public child")) ∨
        (∃ pk : GoArray w8 67, ⌜trace (some (transcriptBytes pk.arr,transcriptBytes chain.arr))⌝ ∗
          r ↦ ExtendedKey.mk pk chain ∗ ⌜err = interface.nil⌝)
      else parseFailure r err (go!"hardened child requires a private parent") }} := by
  intro parent trace
  unfold parent trace
  wp_start_folded as ⟨#ready,node⟩
  have nonzero : (array.mk 67 (tag :: bs)).arr[0]? ≠ some (W8 0) := by simpa using pub
  have nz : array.mk 67 (tag :: bs) ≠ zero_val (GoArray w8 67) := by
    intro eq
    rw [eq] at nonzero
    exact nonzero rfl
  by_cases lo : i.toNat < 2^31
  · wp_apply wp_derive_normal l i lo tag bs len nz cc width primitive
      convert64 convert66 convert98 $$ [$ready $node] as %r %err ⟨node,%pk,%ok,%input,rest⟩
    obtain ⟨success,bytes⟩ := public_parent_input tag bs pk ok pub input
    rw [success,ite_eq_left rfl]
    icases rest with ⟨%t,%chain,%wire,res⟩
    rw [bytes] at wire
    iapply HΦ
    iframe
    rw [ite_eq_left lo]
    iexists chain
    iapply public_child_trace shake tag pub bs (transcriptBytes cc.arr) i.toNat t.arr chain r err wire
    iexact res
  iunfold bip32Ready at ready
  icases ready with ⟨#pkg,_⟩
  wp_apply wp_derive_hardened_public l i cc _ nz nonzero (Nat.le_of_not_lt lo)
    $$ [$pkg $node] as %r %err ⟨node,fail⟩
  iapply HΦ
  rw [ite_eq_right lo]
  iframe

end
end Perennial
