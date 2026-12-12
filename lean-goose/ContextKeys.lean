import SessionRead
import KeyMethods
import ParseKeys

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr.musig2
open P521 P521.Spec

set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

theorem wp_combined_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 }}
      (App (Val (Loc.null @!! go.GoType.PointerType Context.ty @!! go!"CombinedKey")) (Val #()))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      parseFailure p err (go!"missing signer roster") }} := by
  wp_start
  wp_auto
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

variable [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]

-- An empty roster is a separate error from an invalid aggregate x.
theorem wp_combined_key (l : Loc) (c : Context)
    (convert67 : SliceArraySpec (GF := GF) 67) (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗ l ↦ c }}
      (App (Val (l @!! go.GoType.PointerType Context.ty @!! go!"CombinedKey")) (Val #()))
    {{ (pkey : Loc) (err : GoInterface), RET (PairV #pkey #err); l ↦ c ∗
      if c.keys'.len = W64 0 then parseFailure pkey err (go!"missing signer roster")
      else
        let xs := c.group'.pk'.arr
        if wideValue xs < p ∧
            rootValue (wideValue xs) * rootValue (wideValue xs) % p = rhsValue (wideValue xs) then
          iprop(pkey ↦ PublicKey.mk (array.mk 67 (W8 2 :: xs)) ∗ ⌜err = interface.nil⌝)
        else parseFailure pkey err (go!"invalid compressed point") }} := by
  wp_start as ctx
  ihave %hl := typedPointsto_not_null _ _ _ $$ ctx
  iStructNamed ctx
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  wp_if_destruct
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    simp only [ite_eq_left Hif]
    isplitr [ptr msg]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  wp_method_call
  wp_auto
  wp_apply wp_group_key c.group'
  ihave %size := array_len _ _ _ _ $$ x
  change (66 : Int) = ↑c.group'.pk'.arr.length at size
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 66 - W64 0 = W64 66 by rfl]
  ihave data := slice_array x_ptr 66 c.group'.pk' (by omega) $$ x
  wp_apply wp_parseX _ c.group'.pk'.arr (DFrac.own 1) (by omega) convert67 convert66
    $$ [$data] as %pub %err ⟨-,result⟩
  iapply HΦ
  simp only [ite_eq_right Hif]
  isplitr [result]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iexact result

-- PubKey dereferences the result, so the local key must be valid
-- and its fixed-base product must be finite.
theorem wp_context_key (l : Loc) (c : Context)
    (good : wideValue c.key'.key'.arr < n ∧ wideValue c.key'.key'.arr ≠ 0)
    (finite : (Triple.accumulate (wideValue c.key'.key'.arr) 105).z ≠ 0)
    [go.IsStrictlyComparable internal.curve.scalar.ty internal.curve.scalar] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      keysReady (GF := GF) ∗ l ↦ c }}
      (App (Val (l @!! go.GoType.PointerType Context.ty @!! go!"PubKey")) (Val #()))
    {{ (out : GoArray w8 67), RET #(PublicKey.mk out); l ↦ c ∗
      ⌜Compressed (Triple.accumulate (wideValue c.key'.key'.arr) 105) out true⌝ }} := by
  wp_start as ⟨#ready,ctx⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ ctx
  iStructNamed ctx
  wp_auto
  wp_apply wp_pubKey _ c.key' (DFrac.own 1) $$ [$ready $key]
    as %pub ⟨key,%out,%ok,%encoded,data⟩
  rw [ite_eq_left good] at encoded
  have yes : ok = true := by
    simp only [Compressed,ite_eq_right finite] at encoded
    exact encoded.1
  subst ok
  simp only [ite_true]
  wp_auto
  iapply HΦ
  isplitl
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ipureintro
  exact encoded

def rosterEntry (ptr : Loc) (key : GoArray w8 67) : IProp GF :=
  match key.arr with
  | [] => iprop(False)
  | tag :: bs =>
    let x := wideValue bs
    if (tag = W8 2 ∨ tag = W8 3) ∧ x < p ∧ rootValue x * rootValue x % p = rhsValue x then
      iprop(ptr ↦ PublicKey.mk key)
    else iprop(⌜ptr = Loc.null⌝)

theorem wp_signing_keys (l : Loc) (c : Context) (keys : List (GoArray w8 67)) (dq : DFrac)
    (width : ∀ k ∈ keys, k.arr.length = 67)
    (convert67 : SliceArraySpec (GF := GF) 67) (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗
      l ↦ c ∗ c.keys' ↦*{dq} keys }}
      (App (Val (l @!! go.GoType.PointerType Context.ty @!! go!"SigningKeys")) (Val #()))
    {{ (out : GoSlice), RET #out; l ↦ c ∗ c.keys' ↦*{dq} keys ∗
      ∃ ptrs : List Loc, out ↦* ptrs ∗ ⌜ptrs.length = keys.length⌝ ∗
        ([∗list] pair ∈ (ptrs.zip keys).reverse, rosterEntry pair.1 pair.2) }} := by
  wp_start as ⟨ctx,roster⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ ctx
  ihave %dims := ownSlice_len _ _ _ $$ roster
  iStructNamed ctx
  irename keys => source
  wp_auto
  wp_apply wp_slice_make2 (V := Loc) c.keys'.len $$ [] as %out ⟨dest,-⟩
  · ipureintro; exact dims.2
  ihave %olen := ownSlice_len _ _ _ $$ dest
  have size : out.len = c.keys'.len := by
    simp only [List.length_replicate] at olen
    word
  rename_i slot
  irename : (slot ↦ zero_val w64 : IProp GF) => cursor

  -- The output has a populated prefix and an untouched suffix.
  -- Reverse the zipped pairs only in the ownership assertion so each
  -- new key can be added at the head. The slice stays in roster order.
  ihave HI : iprop(∃ (j idx : w64) (ptrs rest : List Loc),
    "i" ∷ i_ptr ↦ j ∗ "cursor" ∷ slot ↦ idx ∗
    "dest" ∷ out ↦* (ptrs ++ rest) ∗
    "%range" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (keys.length : Int)⌝ ∗
    "%len" ∷ ⌜ptrs.length = sint.nat j⌝ ∗
    "owned" ∷ ([∗list] pair ∈ (ptrs.zip (keys.take (sint.nat j))).reverse,
      rosterEntry pair.1 pair.2)) $$ [- HΦ roster key source index group «$res0» keys]
  · iexists (W64 0),_,[],(List.replicate (sint.nat c.keys'.len) (zero_val Loc))
    simp only [List.nil_append,List.zip_nil_left,List.reverse_nil]
    iframe
    isplitr
    · ipureintro; exact ⟨by word,by word⟩
    isplitr
    · ipureintro; rfl
    iapply BigSepL.bigSepL_nil.2
    iempintro
  wp_for HI
  wp_if_destruct
  · have atKey : sint.nat j < keys.length := by word
    obtain ⟨k,hk⟩ : ∃ k, keys[sint.nat j]? = some k := ⟨_,List.getElem?_eq_getElem atKey⟩
    have kw := width k (List.mem_of_getElem? hk)
    simp only [ite_eq_left (And.intro range.1 Hif)]
    wp_apply wp_load_slice_index c.keys' _ keys dq k range.1 $$ [roster] as roster
    · iframe; ipureintro; exact hk
    have inside : sint.Z j < sint.Z out.len := by word
    rw [ite_eq_left (And.intro range.1 inside)]
    wp_auto
    obtain ⟨_ | ⟨tag,bs⟩⟩ := k
    · contradiction
    have bslen : bs.length = 66 := by simpa using kw
    rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 67 - W64 0 = W64 67 by rfl]
    ihave data := slice_array k_ptr 67 (array.mk 67 (tag :: bs)) (by simp [bslen]) $$ k
    wp_apply wp_parsePublic _ tag bs (DFrac.own 1) bslen convert67 convert66 $$ [$data]
      as %ptr %err ⟨-,parsed⟩
    ihave %dsize := ownSlice_len _ _ _ $$ dest
    have plen : ptrs.length = (sint.Z j).toNat := len
    simp only [List.length_append] at dsize
    wp_apply wp_store_slice_index out _ (ptrs ++ rest) ptr $$ [dest] as dest
    · iframe; ipureintro; rw [List.length_append]; word
    wp_for_post
    ihave entry : (rosterEntry ptr (array.mk 67 (tag :: bs)) : IProp GF) $$ [parsed]
    · iunfold rosterEntry
      dsimp only
      split
      · icases parsed with ⟨data,-⟩
        iexact data
      · iunfold parseFailure at parsed
        icases parsed with ⟨%e,%h,_⟩
        ipureintro; exact h.1
    iframe
    iexists (j + W64 1),j,(ptrs ++ [ptr]),rest.tail
    iframe
    have inc : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have same : ptrs.length = (keys.take (sint.nat j)).length := by simp; omega
    rw [inc,List.take_add_one,hk,Option.toList_some,List.zip_append same,List.reverse_append]
    isplitl [dest]
    · rw [List.set_append_right _ _ (show ptrs.length ≤ (sint.Z j).toNat by omega)]
      simp only [plen,Nat.sub_self,List.append_assoc]
      cases rest with
      | nil => simp at dsize; word
      | cons x xs =>
        simp only [List.set_cons_zero,List.tail_cons,List.singleton_append]
        iframe
    isplitr
    · ipureintro; word
    isplitr
    · ipureintro; simp [len]
    simp only [List.zip_cons_cons,List.zip_nil_left,List.reverse_singleton,List.singleton_append]
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    iframe
  have done : sint.nat j = keys.length := by word
  ihave %final := ownSlice_len _ _ _ $$ dest
  have unused : rest = [] := by
    simp only [List.length_append] at final
    apply List.eq_nil_of_length_eq_zero
    word
  subst rest
  rw [done,List.take_length,List.append_nil]
  iapply HΦ
  isplitl [key source index group]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iframe roster
  iexists ptrs
  iframe
  ipureintro
  exact len.trans done

end
end Perennial
