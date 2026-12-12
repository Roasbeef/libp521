import ParseKeys
import PrivateNode
import ParsePoint
import PublicKey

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

theorem wp_node_public_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 }}
      (App (Val (Loc.null @!! go.GoType.PointerType ExtendedKey.ty @!! go!"publicKey")) (Val #()))
    {{ RET (PairV #(zero_val (GoArray w8 67)) #false); True }} := by
  wp_start
  wp_auto
  wp_end

-- A nonzero prefix passes through unchanged. The accessor relies on
-- the constructor to validate public keys before storing them.
def NodePublic (tag : w8) (bs : List w8) (out : GoArray w8 67) (ok : Bool) : Prop :=
  if tag = W8 0 then
    if wideValue bs < n ∧ wideValue bs ≠ 0 then
      Compressed (Triple.accumulate (wideValue bs) 105) out ok
    else ok = false ∧ out = zero_val (GoArray w8 67)
  else ok = true ∧ out = array.mk 67 (tag :: bs)

variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]

theorem wp_node_public (l : Loc) (tag : w8) (bs : List w8) (len : bs.length = 66)
    (cc : GoArray w8 64) (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ bip32Ready (GF := GF) ∗ l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"publicKey")) (Val #()))
    {{ (out : GoArray w8 67) (ok : Bool), RET (PairV #out #ok);
      l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc ∗ ⌜NodePublic tag bs out ok⌝ }} := by
  wp_start as ⟨#ready,node⟩
  iunfold bip32Ready at ready
  icases ready with ⟨#pkg,#curve⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ node
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  iStructNamed node
  icases array_acc (V := w8) _ 0 _ 67 (array.mk 67 (tag :: bs)) tag (by decide)
    rfl $$ key with ⟨head,restore⟩
  rw [show sint.Z (W64 0) = 0 by rfl]
  wp_apply IntoValTyped.wp_load (t := go.byte) _ _ _ $$ head as head
  ispecialize restore $$ head
  rw [show (tag :: bs).set (Int.toNat 0) tag = tag :: bs by rfl]
  wp_if_destruct
  · let tag := W8 0
    let buf_ptr := l.[ExtendedKey, go!"key"]
    let src := slice.mk buf_ptr (W64 67) (W64 67)
    ihave data := slice_array buf_ptr 67 (array.mk 67 (tag :: bs)) (by simp [len]) $$ restore
    have limit : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ 67 := by decide
    icases (ownSlice_split_all (W64 1) src (DFrac.own 1) (tag :: bs) limit).1 $$ data
      with ⟨head,tail⟩
    rw [show (tag :: bs).drop (sint.nat (W64 1)) = bs by rfl,
      show slice.mk (arrayIndexRef w8 (sint.Z (W64 1)) buf_ptr) (W64 67 - W64 1)
        (W64 67 - W64 1) = slice.slice src w8 (W64 1) (W64 67) by rfl]
    wp_apply convert66 _ bs (DFrac.own 1) len $$ tail as tail
    ihave whole : (src ↦* (tag :: bs) : IProp GF) $$ [head tail]
    · iapply (ownSlice_split_all (W64 1) src (DFrac.own 1) (tag :: bs) limit).2
      rw [show (tag :: bs).drop (sint.nat (W64 1)) = bs by rfl]
      iframe
    rw [ownSlice_unseal]
    iunfold ownSliceDef at whole
    icases whole with (nil | ⟨out,_⟩)
    · icases nil with %h
      have e := congrArg (fun s : GoSlice => s.len) h.1
      exact False.elim ((by decide : W64 67 ≠ W64 0) e)

    wp_apply wp_PublicKey bs len $$ curve as %out %ok %result
    iapply HΦ
    isplitl
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    simpa only [NodePublic,ite_true] using result
  · iapply HΦ
    isplitl
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    rw [NodePublic,ite_eq_right Hif]
    exact ⟨rfl,rfl⟩

omit [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar] in
theorem wp_neuter_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 }}
      (App (Val (Loc.null @!! go.GoType.PointerType ExtendedKey.ty @!! go!"Neuter")) (Val #()))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      parseFailure r err (go!"invalid parent key") }} := by
  wp_start
  wp_auto
  wp_apply wp_node_public_nil
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists err
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

-- Owning both nodes separately lets the caller update either copy.
theorem wp_neuter (l : Loc) (tag : w8) (bs : List w8) (len : bs.length = 66)
    (cc : GoArray w8 64) (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ bip32Ready (GF := GF) ∗ l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"Neuter")) (Val #()))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc ∗
      ∃ (out : GoArray w8 67) (ok : Bool), ⌜NodePublic tag bs out ok⌝ ∗
        if ok then r ↦ ExtendedKey.mk out cc ∗ ⌜err = interface.nil⌝
        else parseFailure r err (go!"invalid parent key") }} := by
  wp_start as ⟨#ready,node⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 $$ []
  · iunfold bip32Ready at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_node_public l tag bs len cc convert66 $$ [$ready $node] as %out %ok ⟨node,%res⟩
  cases ok
  · wp_auto
    wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe
    iexists out, false
    simp only [Bool.false_eq_true,ite_false]
    iunfold parseFailure
    isplitr
    · ipureintro
      exact res
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  · ihave %hl := typedPointsto_not_null _ _ _ $$ node
    iStructNamed node
    wp_auto
    iapply HΦ
    isplitl [key chain]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iexists out, true
    simp only [ite_true]
    iframe
    ipureintro
    exact res

omit [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar] in
theorem wp_ecPubKey_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 }}
      (App (Val (Loc.null @!! go.GoType.PointerType ExtendedKey.ty @!! go!"ECPubKey")) (Val #()))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      parseFailure r err (go!"invalid parent key") }} := by
  wp_start
  wp_auto
  wp_apply wp_node_public_nil
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists err
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

omit [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar] in
theorem wp_ecPrivKey_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 }}
      (App (Val (Loc.null @!! go.GoType.PointerType ExtendedKey.ty @!! go!"ECPrivKey")) (Val #()))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      parseFailure r err (go!"private key unavailable") }} := by
  wp_start
  wp_auto
  wp_apply wp_isPrivate_nil
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists err
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

-- The caller may supply a public node directly. In that case publicKey
-- passes its bytes through, and ParsePubKey still checks the point.
theorem wp_ecPubKey (l : Loc) (tag : w8) (bs : List w8) (len : bs.length = 66)
    (cc : GoArray w8 64) (convert66 : SliceArraySpec (GF := GF) 66)
    (convert67 : SliceArraySpec (GF := GF) 67) :
    {{ bip32Ready (GF := GF) ∗ keysReady ∗ l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"ECPubKey")) (Val #()))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc ∗
      ∃ (out : GoArray w8 67) (ok : Bool), ⌜NodePublic tag bs out ok⌝ ∗
        if ok then ∃ (lead : w8) (xs : List w8),
          ⌜out.arr = lead :: xs ∧ xs.length = 66⌝ ∗
          if (lead = W8 2 ∨ lead = W8 3) ∧ wideValue xs < p ∧
              rootValue (wideValue xs) * rootValue (wideValue xs) % p = rhsValue (wideValue xs) then
            r ↦ github_com.roasbeef.libp521.PublicKey.mk out ∗ ⌜err = interface.nil⌝
          else parseFailure r err (go!"invalid compressed point")
        else parseFailure r err (go!"invalid parent key") }} := by
  wp_start as ⟨#ready,#keys,node⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 $$ []
  · iunfold bip32Ready at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  iunfold keysReady at keys
  icases keys with ⟨#root,_⟩
  wp_auto
  wp_apply wp_node_public l tag bs len cc convert66 $$ [$ready $node] as %out %ok ⟨node,%res⟩
  cases ok
  · wp_auto
    wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe
    iexists out, false
    simp only [Bool.false_eq_true,ite_false]
    iunfold parseFailure
    isplitr
    · ipureintro
      exact res
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  · wp_auto
    ihave %width := array_len _ _ _ _ $$ p
    change (67 : Int) = (out.arr.length : Int) at width
    obtain ⟨xs⟩ := out
    cases xs with
    | nil => contradiction
    | cons lead xs =>
      simp only [List.length_cons] at width
      have size : xs.length = 66 := by omega
      ihave data := slice_array p_ptr 67 (array.mk 67 (lead :: xs)) (by simp [size]) $$ p
      rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,
        show W64 67 - W64 0 = W64 67 by rfl]
      wp_apply wp_parsePublic _ lead xs (DFrac.own 1) size convert67 convert66
        $$ [$root $data] as %r %err ⟨data,parsed⟩
      iapply HΦ
      iframe
      iexists (array.mk 67 (lead :: xs)), true
      simp only [ite_true]
      isplitr
      · ipureintro
        exact res
      iexists lead, xs
      iframe
      ipureintro
      exact ⟨rfl,size⟩

-- IsPrivate rules out the all-zero node. ParsePrivateKey separately
-- checks the scalar bound before the key can leave the HD package.
omit [go.IsStrictlyComparable scalar.ty scalar] in
theorem wp_ecPrivKey (l : Loc) (tag : w8) (bs : List w8) (len : bs.length = 66)
    (cc : GoArray w8 64) (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable (go.ArrayType 67 go.byte) (GoArray w8 67)]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ bip32Ready (GF := GF) ∗ keysReady ∗ l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"ECPrivKey")) (Val #()))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc ∗
      if tag = W8 0 ∧ array.mk 67 (tag :: bs) ≠ zero_val (GoArray w8 67) then
        if wideValue bs ≠ 0 ∧ wideValue bs < n then
          r ↦ github_com.roasbeef.libp521.PrivateKey.mk (array.mk 66 bs) ∗ ⌜err = interface.nil⌝
        else parseFailure r err (go!"invalid private scalar")
      else parseFailure r err (go!"private key unavailable") }} := by
  wp_start as ⟨#ready,#keys,node⟩
  iunfold bip32Ready at ready
  icases ready with ⟨#pkg,_⟩
  iunfold keysReady at keys
  icases keys with ⟨#root,_⟩
  wp_auto
  wp_apply wp_isPrivate l _ (DFrac.own 1) $$ [$pkg $node] as node
  simp only [List.getElem?_cons_zero,Option.some.injEq]
  split
  · rename_i valid
    rw [decide_eq_true valid]
    ihave %hl := typedPointsto_not_null _ _ _ $$ node
    iStructNamed node
    wp_auto
    let buf_ptr := l.[ExtendedKey, go!"key"]
    let src := slice.mk buf_ptr (W64 67) (W64 67)
    ihave data := slice_array buf_ptr 67 (array.mk 67 (tag :: bs)) (by simp [len]) $$ key
    have limit : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ 67 := by decide
    icases (ownSlice_split_all (W64 1) src (DFrac.own 1) (tag :: bs) limit).1 $$ data
      with ⟨head,tail⟩
    rw [show (tag :: bs).drop (sint.nat (W64 1)) = bs by rfl,
      show slice.mk (arrayIndexRef w8 (sint.Z (W64 1)) buf_ptr) (W64 67 - W64 1)
        (W64 67 - W64 1) = slice.slice src w8 (W64 1) (W64 67) by rfl]
    wp_apply wp_parsePrivate _ bs (DFrac.own 1) len convert66
      $$ [$root $tail] as %r %err ⟨tail,parsed⟩
    ihave whole : (src ↦* (tag :: bs) : IProp GF) $$ [head tail]
    · iapply (ownSlice_split_all (W64 1) src (DFrac.own 1) (tag :: bs) limit).2
      rw [show (tag :: bs).drop (sint.nat (W64 1)) = bs by rfl]
      iframe
    rw [ownSlice_unseal]
    iunfold ownSliceDef at whole
    icases whole with (nil | ⟨out,_⟩)
    · icases nil with %h
      have e := congrArg (fun s : GoSlice => s.len) h.1
      exact False.elim ((by decide : W64 67 ≠ W64 0) e)

    iapply HΦ
    iframe
    iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · rename_i invalid
    rw [decide_eq_false invalid]
    wp_auto
    wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩

end
end Perennial
