import Encode

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open encoding.binary
open P521 Limbs

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

def readShort (x y : w8) := W16 (uint.Z y) ||| (W16 (uint.Z x) <<< W64 8)

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [package_sem : encoding.binary.Assumptions]

theorem wp_read16 (be : bigEndian) (b : GoSlice) (x y : w8) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗ b ↦* [x,y] }}
      (App (Val (be @!! bigEndian.ty @!! go!"Uint16")) (Val #b))
    {{ RET #(readShort x y); b ↦* [x,y] }} := by
  wp_start as Hb
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ y (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  idx_if
  wp_apply wp_load_slice_index b _ _ _ y (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  wp_auto
  idx_if
  wp_apply wp_load_slice_index b _ _ _ x (by decide) $$ [Hb] with Hb
  · iframe Hb; ipureintro; rfl
  unfold readShort
  iapply HΦ $$ Hb

theorem wp_global_read16 (b : GoSlice) (x y : w8) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗ b ↦* [x,y] }}
      (App (Val ((globalAddr BigEndian) @!! go.PointerType bigEndian.ty @!! go!"Uint16")) (Val #b))
    {{ RET #(readShort x y); b ↦* [x,y] }} := by
  wp_start as Hb
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hinit := isInit_access $$ Hpkg
  icases Hinit with ⟨-, #Hbe, -⟩
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hbe
  wp_apply (wp_load_struct_nofields (V := bigEndian) _ Hnn) as -
  wp_apply wp_read16 _ b x y $$ [$Hb] as Hb
  iapply HΦ $$ Hb
end

-- The Go reader returns an unsigned integer. In particular the high
-- seven bits are still present when the caller checks the field bound.
theorem short_value (x y : w8) :
    (readShort x y).toNat = wideValue [x,y] := by
  change (readShort x y).toNat = (0*256+x.toNat)*256+y.toNat
  change ((W16 (uint.Z y)) ||| (W16 (uint.Z x) <<< (8 : Nat))).toNat = _
  rw [BitVec.toNat_or, Nat.or_comm,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  have cast (v : w8) : (W16 (uint.Z v)).toNat = v.toNat := by
    simp [W16,uint.Z] <;> omega
  rw [cast,cast,Nat.mul_comm,Nat.mod_eq_of_lt (by omega),← Nat.two_pow_add_eq_or_of_lt y.isLt]
  omega

theorem word_value (pre chunk : List w8) (len : chunk.length = 8) :
    wideValue (pre ++ chunk) =
      wideValue pre * 2^64 + (leToU64 chunk.reverse).toNat := by
  have bound := LittleEndian.combine_bound chunk.reverse
  rw [List.length_reverse,len] at bound
  rw [leToU64_unseal,leToU64Def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  obtain ⟨a,b,c,d,e,f,g,h,rfl⟩ : ∃ a b c d e f g h, chunk=[a,b,c,d,e,f,g,h] := by
    match chunk, len with
    | [a,b,c,d,e,f,g,h], _ => exact ⟨_,_,_,_,_,_,_,_,rfl⟩
  unfold wideValue Spec.num
  rw [← Array.foldl_toList,← Array.foldl_toList]
  simp only [List.map_append,List.map_cons,List.map_nil,List.foldl_append,
    List.foldl_cons,List.foldl_nil,UInt8.toNat_ofBitVec,List.reverse_cons,
    List.reverse_nil,List.cons_append,List.nil_append,LittleEndian.combine]
  omega
end
end Perennial
