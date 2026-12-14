import PackedPoint
import Master
import NodePublic
import ChildIndex
import AddGenerator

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

theorem wp_derive_nil (i : w32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 }}
      (App (Val (Loc.null @!! go.GoType.PointerType ExtendedKey.ty @!! go!"Derive")) (Val #i))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      parseFailure r err (go!"invalid parent key") }} := by
  wp_start
  wp_auto
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists err
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

variable [go.IsStrictlyComparable (go.ArrayType 67 go.byte) (GoArray w8 67)]

theorem wp_derive_zero (l : Loc) (i : w32) (cc : GoArray w8 64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 ∗
      l ↦ ExtendedKey.mk (zero_val (GoArray w8 67)) cc }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"Derive")) (Val #i))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      l ↦ ExtendedKey.mk (zero_val (GoArray w8 67)) cc ∗
      parseFailure r err (go!"invalid parent key") }} := by
  wp_start as node
  ihave %hl := typedPointsto_not_null _ _ _ $$ node
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  iStructNamed node
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  isplitl [key chain]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iunfold parseFailure
  iexists err
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

theorem wp_derive_hardened_public (l : Loc) (i : w32) (cc : GoArray w8 64)
    (k : GoArray w8 67) (nz : k ≠ zero_val (GoArray w8 67))
    (pub : k.arr[0]? ≠ some (W8 0)) (hi : 2^31 ≤ i.toNat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 ∗
      l ↦ ExtendedKey.mk k cc }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"Derive")) (Val #i))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      l ↦ ExtendedKey.mk k cc ∗
      parseFailure r err (go!"hardened child requires a private parent") }} := by
  wp_start as node
  ihave %hl := typedPointsto_not_null _ _ _ $$ node
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  iStructNamed node
  rw [decide_eq_false nz]
  wp_auto
  rw [decide_eq_true (show uint.Z (W32 2147483648) ≤ uint.Z i by word)]
  ihave parent : (l ↦ ExtendedKey.mk k cc : IProp GF) $$ [key chain]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_auto
  wp_apply wp_isPrivate l (ExtendedKey.mk k cc) (DFrac.own 1) $$ [$parent] as node
  rw [decide_eq_false (show ¬ ((ExtendedKey.mk k cc).key'.arr[0]? = some (W8 0) ∧
    (ExtendedKey.mk k cc).key' ≠ zero_val (GoArray w8 67)) from fun h => pub h.1)]
  wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
  iapply HΦ
  iframe
  iunfold parseFailure
  iexists err
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩
variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]

-- A zero private sum fails in the constructor. On the public path
-- compression rejects a sum at infinity before allocating the child.
def childResult (tag : w8) (bs ts : List w8) (cc : GoArray w8 64)
    (r : Loc) (err : GoInterface) : IProp GF :=
  if tag = W8 0 then
    if wideValue bs < n ∧ wideValue ts < n then
      iprop(∃ d : GoArray w8 66,
        ⌜transcriptBytes d.arr = be 66 ((wideValue bs + wideValue ts)%n)⌝ ∗
        if d = zero_val (GoArray w8 66) then parseFailure r err (go!"invalid zero private key")
        else r ↦ ExtendedKey.mk (array.mk 67 (W8 0 :: d.arr)) cc ∗ ⌜err = interface.nil⌝)
    else parseFailure r err (go!"invalid private scalar")
  else iprop(∃ (pub : GoArray w8 67) (ok : Bool),
    ⌜if CanLift (wideValue bs) (tag-W8 2).toNat ∧ wideValue ts < n then
        Compressed ((liftTriple (wideValue bs) (tag-W8 2).toNat).sum
          (Triple.accumulate (wideValue ts) 105)) pub ok
      else ok = false ∧ pub = zero_val (GoArray w8 67)⌝ ∗
    if ok then r ↦ ExtendedKey.mk pub cc ∗ ⌜err = interface.nil⌝
    else parseFailure r err (go!"invalid public child"))

-- Both normal paths hash the packed public key, even when the
-- parent holds a scalar. Only the child calculation depends on its tag.
theorem wp_derive_normal (l : Loc) (i : w32) (lo : i.toNat < 2^31)
    (tag : w8) (bs : List w8) (len : bs.length = 66)
    (nz : array.mk 67 (tag :: bs) ≠ zero_val (GoArray w8 67))
    (cc : GoArray w8 64) (width : cc.arr.length = 64)
    (primitive : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 162))
    (convert64 : SliceArraySpec (GF := GF) 64)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (convert98 : SliceArraySpec (GF := GF) 98) :
    {{ bip32Ready (GF := GF) ∗ l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"Derive")) (Val #i))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc ∗
      ∃ (pk : GoArray w8 67) (ok : Bool), ⌜NodePublic tag bs pk ok⌝ ∗
        if ok then ∃ (t : GoArray w8 66) (chain : GoArray w8 64),
          ⌜let node := Spec.split Spec.shake "hd/normal"
            [transcriptBytes cc.arr,packSEC (transcriptBytes pk.arr),be 4 i.toNat];
            transcriptBytes t.arr = be 66 node.1 ∧ transcriptBytes chain.arr = node.2⌝ ∗
          childResult tag bs t.arr chain r err
        else parseFailure r err (go!"invalid parent key") }} := by
  wp_start as ⟨#ready,node⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 $$ []
  · iunfold bip32Ready at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  ihave %hl := typedPointsto_not_null _ _ _ $$ node
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  iStructNamed node
  rw [decide_eq_false nz]
  wp_auto
  rw [decide_eq_false (show ¬uint.Z (W32 2147483648) ≤ uint.Z i by word)]
  ihave parent : (l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc : IProp GF) $$ [key chain]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_auto
  wp_apply wp_node_public l tag bs len cc convert66 $$ [$ready $parent] as %pk %ok ⟨node,%hpk⟩
  cases ok
  · wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe
    iexists pk, false
    isplitr
    · ipureintro; exact hpk
    simp only [Bool.false_eq_true,ite_false]
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  wp_auto
  have plen : pk.arr.length = 67 := by
    have h := hpk
    unfold NodePublic at h
    split at h
    · split at h
      · unfold Compressed at h
        split at h
        · exact False.elim ((by decide : true ≠ false) h.1)
        · have size := congrArg Array.size h.2
          simpa [be] using size
      · exact False.elim ((by decide : true ≠ false) h.1)
    · rw [h.2]; simp [len]
  ihave #curvePkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold bip32Ready at ready
    icases ready with ⟨_,curve⟩
    iunfold curveReady at curve
    icases curve with ⟨init,_⟩
    iexact init
  wp_apply wp_Pack pk.arr plen convert66
  wp_apply wp_global_append32 slice.nil [] i as %idx ⟨index,-⟩
  · isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_apply wp_shakeProfile
  iStructNamed node
  have size : (packedSEC pk.arr).length = 66 := by
    match h : pk.arr with
    | [] | [_] => simp [h] at plen
    | tag :: b :: xs =>
      rw [h] at plen
      simp only [List.length_cons] at plen
      simp only [packedSEC,List.length_cons]
      omega
  let cp := l.[ExtendedKey, go!"chain"]
  let cs := slice.mk cp (W64 64) (W64 64)
  let ps := slice.mk packed_ptr (W64 66) (W64 66)
  ihave code := slice_array cp 64 cc (by omega) $$ chain
  ihave data := slice_array packed_ptr 66 (array.mk 66 (packedSEC pk.arr)) (by simp [size]) $$ packed
  simp only [show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0,
    show W64 64 - W64 0 = W64 64 by rfl, show W64 66 - W64 0 = W64 66 by rfl]
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [cs,ps,idx]
  isplitr
  · ipureintro; rfl
  iintro %loc ⟨headers,-⟩
  wp_auto
  rw [List.nil_append]
  wp_apply wp_split (Profile.mk (go!"SHAKE256") (functions crypto.sha3.SumSHAKE256 []))
    Spec.shake (go!"hd/normal") "hd/normal" _ [cs,ps,idx]
    [cc.arr,packedSEC pk.arr,(u32Le i).reverse] (DFrac.own 1) (DFrac.own 1)
    rfl rfl rfl primitive convert64 convert98 $$ [headers code data index] as %t %next ⟨-,inputs,%result⟩
  · iframe
    simp only [List.zip_cons_cons,List.zip_nil_left]
    iframe
    iapply BigSepL.bigSepL_nil.2
    iempintro
  simp only [List.map_cons,List.map_nil,child_index_bytes] at result
  have eq : transcriptBytes (packedSEC pk.arr) = packSEC (transcriptBytes pk.arr) :=
    packedSEC_bytes pk.arr
  rw [eq] at result
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨code,-⟩
  rw [ownSlice_unseal]
  iunfold ownSliceDef at code
  icases code with (nil | ⟨chain,_⟩)
  · icases nil with %h
    have e := congrArg (fun s : GoSlice => s.len) h.1
    exact False.elim ((by decide : W64 64 ≠ W64 0) e)
  ihave parent : (l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc : IProp GF) $$ [key chain]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_apply wp_isPrivate l _ (DFrac.own 1) $$ [$parent] as node
  have lt : t.arr.length = 66 := by
    have eq := congrArg Array.size result.1
    simpa [transcriptBytes,be] using eq
  simp only [List.getElem?_cons_zero,Option.some.injEq,nz,not_false_eq_true,_root_.and_true]
  iunfold bip32Ready at ready
  icases ready with ⟨-,#curve⟩
  by_cases priv : tag = W8 0
  case neg =>
    rw [decide_eq_false priv]
    wp_auto
    iStructNamed node
    wp_apply wp_addGenerator tag bs t.arr len lt convert66 $$ curve as %out %ok %child
    ihave parent : (l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc : IProp GF) $$ [key chain]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    cases ok
    · wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
      iapply HΦ
      iframe
      iexists pk, true
      simp only [ite_true]
      isplitr
      · ipureintro; exact hpk
      iexists t, next
      isplitr
      · ipureintro; exact result
      iunfold childResult
      rw [ite_eq_right priv]
      iexists out, false
      isplitr
      · ipureintro; exact child
      simp only [Bool.false_eq_true,ite_false]
      iunfold parseFailure
      iexists err
      iframe
      ipureintro
      exact ⟨rfl,rfl⟩
    wp_auto
    iapply HΦ
    iframe
    iexists pk, true
    simp only [ite_true]
    isplitr
    · ipureintro; exact hpk
    iexists t, next
    isplitr
    · ipureintro; exact result
    iunfold childResult
    rw [ite_eq_right priv]
    iexists out, true
    simp only [ite_true]
    iframe
    ipureintro
    exact child
  rw [decide_eq_true priv]
  wp_auto
  iStructNamed node
  let buf_ptr := l.[ExtendedKey, go!"key"]
  let src := slice.mk buf_ptr (W64 67) (W64 67)
  ihave data := slice_array buf_ptr 67 (array.mk 67 (tag :: bs)) (by simp [len]) $$ key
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

  ihave parent : (l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc : IProp GF) $$ [out chain]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_apply wp_AddScalars bs t.arr len lt as %d %ok %sum
  split at sum
  case isFalse invalid =>
    obtain ⟨rfl,_⟩ := sum
    wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe
    iexists pk, true
    simp only [ite_true]
    isplitr
    · ipureintro; exact hpk
    iexists t, next
    isplitr
    · ipureintro; exact result
    iunfold childResult
    rw [ite_eq_left priv,ite_eq_right invalid]
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  rename_i valid
  obtain ⟨rfl,val⟩ := sum
  wp_auto
  by_cases zero : d = zero_val (GoArray w8 66)
  · subst d
    wp_apply wp_privateKey_zero next as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe
    iexists pk, true
    simp only [ite_true]
    isplitr
    · ipureintro; exact hpk
    iexists t, next
    isplitr
    · ipureintro; exact result
    iunfold childResult
    rw [ite_eq_left priv,ite_eq_left valid]
    iexists (zero_val (GoArray w8 66))
    simp only [ite_true]
    isplitr
    · ipureintro; exact val
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  have size : d.arr.length = 66 := by
    have eq := congrArg Array.size val
    simpa [be] using eq
  wp_apply wp_privateKey d.arr size zero next as %r child
  iapply HΦ
  iframe
  iexists pk, true
  simp only [ite_true]
  isplitr
  · ipureintro; exact hpk
  iexists t, next
  isplitr
  · ipureintro; exact result
  iunfold childResult
  rw [ite_eq_left priv,ite_eq_left valid]
  iexists d
  rw [ite_eq_right zero]
  iframe
  ipureintro
  exact ⟨val,rfl⟩

-- Hardened derivation hashes the scalar tail. The same bytes are
-- borrowed again for AddScalars after split returns the parent.
omit [go.IsStrictlyComparable scalar.ty scalar] in
theorem wp_derive_hardened (l : Loc) (i : w32) (hi : 2^31 ≤ i.toNat)
    (tag : w8) (priv : tag = W8 0) (bs : List w8) (len : bs.length = 66)
    (nz : array.mk 67 (tag :: bs) ≠ zero_val (GoArray w8 67))
    (cc : GoArray w8 64) (width : cc.arr.length = 64)
    (primitive : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 162))
    (convert64 : SliceArraySpec (GF := GF) 64)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (convert98 : SliceArraySpec (GF := GF) 98) :
    {{ bip32Ready (GF := GF) ∗ l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc }}
      (App (Val (l @!! go.GoType.PointerType ExtendedKey.ty @!! go!"Derive")) (Val #i))
    {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc ∗
      ∃ (t : GoArray w8 66) (chain : GoArray w8 64),
          ⌜let node := Spec.split Spec.shake "hd/hardened"
            [transcriptBytes cc.arr,transcriptBytes bs,be 4 i.toNat];
            transcriptBytes t.arr = be 66 node.1 ∧ transcriptBytes chain.arr = node.2⌝ ∗
          childResult tag bs t.arr chain r err }} := by
  wp_start as ⟨#ready,node⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.bip32 $$ []
  · iunfold bip32Ready at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  ihave %hl := typedPointsto_not_null _ _ _ $$ node
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  iStructNamed node
  rw [decide_eq_false nz]
  wp_auto
  rw [decide_eq_true (show uint.Z (W32 2147483648) ≤ uint.Z i by word)]
  ihave parent : (l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc : IProp GF) $$ [key chain]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_auto
  wp_apply wp_isPrivate l (ExtendedKey.mk (array.mk 67 (tag :: bs)) cc) (DFrac.own 1)
    $$ [$parent] as node
  rw [decide_eq_true (show (ExtendedKey.mk (array.mk 67 (tag :: bs)) cc).key'.arr[0]? =
    some (W8 0) ∧ (ExtendedKey.mk (array.mk 67 (tag :: bs)) cc).key' ≠ zero_val (GoArray w8 67)
    from ⟨by simp [priv],nz⟩)]
  wp_auto
  wp_apply wp_global_append32 slice.nil [] i as %idx ⟨index,-⟩
  · isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_apply wp_shakeProfile
  iStructNamed node
  let buf_ptr := l.[ExtendedKey, go!"key"]
  let src := slice.mk buf_ptr (W64 67) (W64 67)
  ihave data := slice_array buf_ptr 67 (array.mk 67 (tag :: bs)) (by simp [len]) $$ key
  have limit : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ 67 := by decide
  icases (ownSlice_split_all (W64 1) src (DFrac.own 1) (tag :: bs) limit).1 $$ data
    with ⟨head,data⟩
  rw [show (tag :: bs).drop (sint.nat (W64 1)) = bs by rfl,
    show slice.mk (arrayIndexRef w8 (sint.Z (W64 1)) buf_ptr) (W64 67 - W64 1)
      (W64 67 - W64 1) = slice.slice src w8 (W64 1) (W64 67) by rfl]
  let cp := l.[ExtendedKey, go!"chain"]
  let cs := slice.mk cp (W64 64) (W64 64)
  let ps := slice.slice src w8 (W64 1) (W64 67)
  ihave code := slice_array cp 64 cc (by omega) $$ chain
  simp only [show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0,
    show W64 64 - W64 0 = W64 64 by rfl]
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [cs,ps,idx]
  isplitr
  · ipureintro; rfl
  iintro %loc ⟨headers,-⟩
  wp_auto
  rw [List.nil_append]
  wp_apply wp_split (Profile.mk (go!"SHAKE256") (functions crypto.sha3.SumSHAKE256 []))
    Spec.shake (go!"hd/hardened") "hd/hardened" _ [cs,ps,idx]
    [cc.arr,bs,(u32Le i).reverse] (DFrac.own 1) (DFrac.own 1)
    rfl rfl rfl primitive convert64 convert98 $$ [headers code data index] as %t %next ⟨-,inputs,%result⟩
  · iframe
    simp only [List.zip_cons_cons,List.zip_nil_left]
    iframe
    iapply BigSepL.bigSepL_nil.2
    iempintro
  simp only [List.map_cons,List.map_nil,child_index_bytes] at result
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨code,rest⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ rest with ⟨tail,-⟩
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

  iunfold ownSliceDef at code
  icases code with (nil | ⟨chain,_⟩)
  · icases nil with %h
    have e := congrArg (fun s : GoSlice => s.len) h.1
    exact False.elim ((by decide : W64 64 ≠ W64 0) e)
  ihave parent : (l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc : IProp GF) $$ [out chain]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_apply wp_isPrivate l _ (DFrac.own 1) $$ [$parent] as node
  have lt : t.arr.length = 66 := by
    have eq := congrArg Array.size result.1
    simpa [transcriptBytes,be] using eq
  simp only [List.getElem?_cons_zero,Option.some.injEq,nz,not_false_eq_true,_root_.and_true]
  rw [decide_eq_true priv]
  wp_auto
  iStructNamed node
  let buf_ptr := l.[ExtendedKey, go!"key"]
  let src := slice.mk buf_ptr (W64 67) (W64 67)
  ihave data := slice_array buf_ptr 67 (array.mk 67 (tag :: bs)) (by simp [len]) $$ key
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

  ihave parent : (l ↦ ExtendedKey.mk (array.mk 67 (tag :: bs)) cc : IProp GF) $$ [out chain]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_apply wp_AddScalars bs t.arr len lt as %d %ok %sum
  split at sum
  case isFalse invalid =>
    obtain ⟨rfl,_⟩ := sum
    wp_apply errors.New.wp_proof _ as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe
    iexists t, next
    isplitr
    · ipureintro; exact result
    iunfold childResult
    rw [ite_eq_left priv,ite_eq_right invalid]
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  rename_i valid
  obtain ⟨rfl,val⟩ := sum
  wp_auto
  by_cases zero : d = zero_val (GoArray w8 66)
  · subst d
    wp_apply wp_privateKey_zero next as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe
    iexists t, next
    isplitr
    · ipureintro; exact result
    iunfold childResult
    rw [ite_eq_left priv,ite_eq_left valid]
    iexists (zero_val (GoArray w8 66))
    simp only [ite_true]
    isplitr
    · ipureintro; exact val
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  have size : d.arr.length = 66 := by
    have eq := congrArg Array.size val
    simpa [be] using eq
  wp_apply wp_privateKey d.arr size zero next as %r child
  iapply HΦ
  iframe
  iexists t, next
  isplitr
  · ipureintro; exact result
  iunfold childResult
  rw [ite_eq_left priv,ite_eq_left valid]
  iexists d
  rw [ite_eq_right zero]
  iframe
  ipureintro
  exact ⟨val,rfl⟩
end
end Perennial
