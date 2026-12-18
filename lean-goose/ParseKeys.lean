import CompactWire
import PackedPoint
import KeyMethods

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open P521 P521.Spec

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2048

-- Big-endian decoding is zero exactly when every byte is zero. The
-- accumulator can only grow, so this holds for any starting value.
private theorem fold_zero (bs : List w8) (acc : Nat) :
    (bs.map UInt8.ofBitVec).foldl (fun z b => z*256+b.toNat) acc = 0 ↔
      acc = 0 ∧ bs = List.replicate bs.length (W8 0) := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    simp only [List.length_cons,List.replicate_succ,List.cons.injEq,UInt8.toNat_ofBitVec]
    have zero : b.toNat = 0 ↔ b = W8 0 := by
      constructor
      · exact fun h => BitVec.eq_of_toNat_eq h
      · rintro rfl; rfl
    simp [Nat.add_eq_zero_iff,zero,and_assoc]
    omega

theorem bytes_zero (bs : List w8) (len : bs.length = 66) :
    wideValue bs = 0 ↔ array.mk 66 bs = zero_val (GoArray w8 66) := by
  unfold wideValue num
  rw [← Array.foldl_toList,List.toList_toArray,fold_zero,len]
  change _ ↔ array.mk 66 bs = array.mk 66 (List.replicate 66 (W8 0))
  simp

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

-- A parse failure returns no key and an error whose Error method
-- gives the diagnostic for the failed check.
def parseFailure [go.Semantics] (l : Loc) (err : GoInterface) (text : GoString) : IProp GF :=
  iprop(∃ e : GoInterfaceOk,
    ⌜l = Loc.null ∧ err = interface.ok e⌝ ∗ ⌜errors.IsPointerError e⌝ ∗
    □ ∀ Φ : val → IProp GF, ▷ Φ #text -∗
      WP (App (Val #(methods e.ty go!"Error" e.v)) (Val #())) {{ Φ }})

section
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.Assumptions]

theorem wp_parsePrivate_length (b : GoSlice) (bad : b.len ≠ W64 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (@! ParsePrivateKey)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      parseFailure l err (go!"invalid private key length") }} := by
  wp_start
  wp_auto
  rw [decide_eq_false bad]
  wp_auto
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

-- The all-zero array short-circuits before the scalar range check.
-- Together the two checks accept exactly the nonzero residues below n.
theorem wp_parsePrivate (b : GoSlice) (bs : List w8) (dq : DFrac)
    (len : bs.length = 66) (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗ b ↦*{dq} bs }}
      (App (Val (@! ParsePrivateKey)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); b ↦*{dq} bs ∗
      if wideValue bs ≠ 0 ∧ wideValue bs < n then
        l ↦ PrivateKey.mk (array.mk 66 bs) ∗ ⌜err = interface.nil⌝
      else parseFailure l err (go!"invalid private scalar") }} := by
  wp_start as src
  ihave %dims := ownSlice_len _ _ _ $$ src
  have full : b.len = W64 66 := by word
  wp_auto
  rw [full]
  wp_auto
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 66 go.byte) (V := GoArray w8 66)
    (array.mk 66 bs) (zero_val (GoArray w8 66)))
  wp_apply convert66 b bs dq len $$ src as src
  wp_if_destruct
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    rw [ite_eq_right (fun h => h.1 ((bytes_zero bs len).mpr Hif))]
    iframe
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  have nz := mt (bytes_zero bs len).mp Hif
  wp_apply wp_ValidScalar bs len
  wp_if_destruct
  · rw [show ((66 : Nat) : Int) = 66 by rfl]
    wp_auto
    iapply HΦ
    rw [ite_eq_left ⟨nz,Hif⟩]
    iframe
    ipureintro
    rfl
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    rw [ite_eq_right (fun h => Hif h.2)]
    iframe
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩

theorem wp_parsePublic_length (b : GoSlice) (bad : b.len ≠ W64 67) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (@! ParsePubKey)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      parseFailure l err (go!"invalid compressed key length") }} := by
  wp_start
  wp_auto
  rw [decide_eq_false bad]
  wp_auto
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

theorem wp_parsePublic (b : GoSlice) (tag : w8) (xs : List w8) (dq : DFrac)
    (len : xs.length = 66) (convert67 : SliceArraySpec (GF := GF) 67)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗ b ↦*{dq} (tag :: xs) }}
      (App (Val (@! ParsePubKey)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); b ↦*{dq} (tag :: xs) ∗
      if (tag = W8 2 ∨ tag = W8 3) ∧ wideValue xs < p ∧
          rootValue (wideValue xs) * rootValue (wideValue xs) % p = rhsValue (wideValue xs) then
        l ↦ PublicKey.mk (array.mk 67 (tag :: xs)) ∗ ⌜err = interface.nil⌝
      else parseFailure l err (go!"invalid compressed point") }} := by
  wp_start as src
  ihave %dims := ownSlice_len _ _ _ $$ src
  have width : (tag :: xs).length = 67 := by simp [len]
  have full : b.len = W64 67 := by word
  wp_auto
  rw [full]
  wp_auto
  wp_apply convert67 b _ dq width $$ src as src
  wp_apply wp_ValidPoint tag xs len convert66
  wp_if_destruct
  · rw [show ((67 : Nat) : Int) = 67 by rfl]
    wp_auto
    iapply HΦ
    rw [ite_eq_left Hif]
    iframe
    ipureintro
    rfl
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    rw [ite_eq_right Hif]
    iframe
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩

theorem wp_parsePackedKey_length (b : GoSlice) (bad : b.len ≠ W64 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (@! ParsePacked)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      parseFailure l err (go!"invalid packed key length") }} := by
  wp_start
  wp_auto
  rw [decide_eq_false bad]
  wp_auto
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

-- Unpack restores the parity prefix before the SEC parser runs.
theorem wp_parsePackedKey (b : GoSlice) (xs : List w8) (dq : DFrac)
    (len : xs.length = 66) (convert67 : SliceArraySpec (GF := GF) 67)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗ b ↦*{dq} xs }}
      (App (Val (@! ParsePacked)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); b ↦*{dq} xs ∗
      if PackedValid xs then
        l ↦ PublicKey.mk (array.mk 67 (unpackedSEC xs)) ∗ ⌜err = interface.nil⌝
      else parseFailure l err (go!"invalid compressed point") }} := by
  wp_start as src
  ihave %dims := ownSlice_len _ _ _ $$ src
  have full : b.len = W64 66 := by word
  wp_auto
  rw [full]
  wp_auto
  wp_apply convert66 b _ dq len $$ src as src
  wp_apply wp_Unpack xs len
  obtain _ | ⟨t,rest⟩ := xs
  · contradiction
  rw [unpackedSEC]
  let tag := W8 2 + (t >>> W64 7)
  let point := (t &&& W8 127) :: rest
  have v := unpacked_values t rest (by simpa using len)
  have valid : tag = W8 2 ∨ tag = W8 3 := by
    have bit := v.2.2
    rw [← v.2.1] at bit
    unfold tag
    word
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 67 - W64 0 = W64 67 by rfl]
  ihave data := slice_array sec_ptr 67 (array.mk 67 (tag :: point)) (by simp [point]; simp at len; omega) $$ sec
  wp_apply wp_parsePublic _ tag point (DFrac.own 1) len convert67 convert66
    $$ [$data] as %l %err ⟨-,parsed⟩
  iapply HΦ
  have x : wideValue point = wideValue (t :: rest) % 2^527 := v.1
  simp only [valid,_root_.true_and,x]
  iframe

end

section
open github_com.roasbeef.libp521.schnorr
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

theorem wp_parseX_length (b : GoSlice) (bad : b.len ≠ W64 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (@! github_com.roasbeef.libp521.schnorr.ParsePubKey)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      parseFailure l err (go!"invalid packed key length") }} := by
  wp_start
  wp_auto
  wp_apply wp_parsePackedKey_length b bad as %l %err result
  iapply HΦ
  iexact result

theorem wp_parseX (b : GoSlice) (xs : List w8) (dq : DFrac)
    (len : xs.length = 66) (convert67 : SliceArraySpec (GF := GF) 67)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗ b ↦*{dq} xs }}
      (App (Val (@! github_com.roasbeef.libp521.schnorr.ParsePubKey)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); b ↦*{dq} xs ∗
      if PackedValid xs then
        l ↦ PublicKey.mk (array.mk 67 (unpackedSEC xs)) ∗ ⌜err = interface.nil⌝
      else parseFailure l err (go!"invalid compressed point") }} := by
  wp_start as src
  wp_auto
  wp_apply wp_parsePackedKey b xs dq len convert67 convert66 $$ [$src] as %l %err ⟨src,result⟩
  iapply HΦ
  iframe

theorem wp_parseSignature_length (b : GoSlice) (bad : b.len ≠ W64 131) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (@! ParseSignature)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      parseFailure l err (go!"invalid signature length") }} := by
  wp_start
  wp_auto
  rw [decide_eq_false bad]
  wp_auto
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

-- Parsing checks the packed point and scalar. Signature verification
-- still needs to check the Schnorr equation against a key and message.
theorem wp_parseSignature (b : GoSlice) (xs : List w8) (dq : DFrac)
    (len : xs.length = 131) (convert131 : SliceArraySpec (GF := GF) 131)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable internal.curve.scalar.ty internal.curve.scalar] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗ b ↦*{dq} xs }}
      (App (Val (@! ParseSignature)) (Val #b))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); b ↦*{dq} xs ∗
      if PackedValid ((expandBytes xs).take 66) ∧ wideValue ((expandBytes xs).drop 66) < n then
        l ↦ Signature.mk (array.mk 132 (expandBytes xs)) ∗ ⌜err = interface.nil⌝
      else parseFailure l err (go!"noncanonical signature") }} := by
  wp_start as src
  ihave %dims := ownSlice_len _ _ _ $$ src
  have full : b.len = W64 131 := by word
  wp_auto
  rw [full]
  wp_auto
  wp_apply convert131 b _ dq len $$ src as src
  wp_apply wp_ExpandSignature xs len
  wp_apply wp_ValidSignature (expandBytes xs) (expandBytes_len len) convert66
  wp_if_destruct
  · iapply HΦ
    rw [ite_eq_left Hif]
    iframe
    ipureintro
    rfl
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    rw [ite_eq_right Hif]
    iframe
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
end
end
end Perennial
