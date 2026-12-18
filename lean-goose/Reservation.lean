import SessionInit
import SessionOptions
import KeyBytes
import ParseKeys
import Perennial.Proof.io.Link
import NonceGen
import PublicKey

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- Reading the public commitments needs only a share of the immutable field.
theorem wp_reservation_public (l : Loc) (own : PublicNonce) (dq : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       l.[Reservation, go!"own"] ↦{dq} own }}
      (App (Val (l @!! go.GoType.PointerType Reservation.ty @!! go!"Public")) (Val #()))
    {{ RET #own; l.[Reservation, go!"own"] ↦{dq} own }} := by
  wp_start as data
  wp_auto
  wp_end

open sync.atomic

-- The nil receiver fails before accessing the flag.
theorem wp_claim_nil (g : SigningGroup) (i : w64) (secret : GoArray w8 66) (early : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (App (App (Val (Loc.null @!! go.GoType.PointerType Reservation.ty @!! go!"Claim"))
        (Val #g)) (Val #i)) (Val #secret)) (Val #early))
    {{ RET (PairV (PairV #(zero_val PublicNonce) #func.nil) #false); True }} := by
  wp_start
  wp_auto
  wp_end

variable [go.IsStrictlyComparable field.ty field]

def reservationData (l : Loc) (key : GoArray w8 66) (own : PublicNonce)
    (k1 k2 : scalar) : IProp GF :=
  iprop(l.[Reservation, go!"key"] ↦ key ∗ l.[Reservation, go!"own"] ↦ own ∗
    l.[Reservation, go!"k1"] ↦ k1 ∗ l.[Reservation, go!"k2"] ↦ k2)

def firstClaimResult (l : Loc) (g : SigningGroup) (i : w64) (bs : List w8) (early : Bool)
    (key : GoArray w8 66) (own : PublicNonce) (k1 k2 : scalar)
    (roster : List (GoArray w8 66)) (dq : DFrac) (m : List w8) (sp : Spec.Profile)
    (out : PublicNonce) (finish : GoFunc) (ok : Bool) [DecidableEq PublicNonce] : IProp GF :=
  iprop(reservationData l key own (zero_val scalar) (zero_val scalar) ∗
      ⌜ok = true ↔ wideValue bs < n ∧ wideValue bs ≠ 0 ∧ 0 ≤ sint.Z i ∧
        roster[(sint.Z i).toNat]? = some key⌝ ∗
      if ok then ⌜out = own ∧ finish ≠ func.nil⌝ ∗ NonceCalls finish sp g i early m key own
          roster dq (wideValue bs) (decodeWords k1) (decodeWords k2)
      else ⌜out = zero_val PublicNonce ∧ finish = func.nil⌝)

section
variable [atomic_sem : sync.atomic.Assumptions]

private theorem wp_claim_core (l : Loc) (present : l ≠ Loc.null) (g : SigningGroup)
    (i : w64) (bs : List w8) (early : Bool) (len : bs.length = 66)
    (key : GoArray w8 66) (own : PublicNonce) (k1 k2 : scalar)
    (c1 : CanonicalScalar k1) (c2 : CanonicalScalar k2)
    (roster : List (GoArray w8 66)) (dq : DFrac) (m : List w8)
    (sp : Spec.Profile) (hid : transcriptBytes g.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [DecidableEq PublicNonce] [go.IsStrictlyComparable PublicNonce.ty PublicNonce]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]
    [go.IsStrictlyComparable scalar.ty scalar]
    (gate lost spent : IProp GF)
    (take : {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ gate }}
      (App (Val (l.[Reservation, go!"used"] @!! go.GoType.PointerType Bool'.ty @!! go!"Swap"))
        (Val #true))
      {{ (old : Bool), RET #old; if old then lost else spent ∗ reservationData l key own k1 k2 }}) :
    {{ curveReady (GF := GF) ∗ isPkgInit pkg_id.sync.atomic ∗ g.keys' ↦*{dq} roster ∗ gate }}
      (App (App (App (App (Val (l @!! go.GoType.PointerType Reservation.ty @!! go!"Claim"))
        (Val #g)) (Val #i)) (Val #(array.mk 66 bs))) (Val #early))
    {{ (out : PublicNonce) (finish : GoFunc) (ok : Bool), RET (PairV (PairV #out #finish) #ok);
      g.keys' ↦*{dq} roster ∗
      ((lost ∗ ⌜out = zero_val PublicNonce ∧ finish = func.nil ∧ ok = false⌝) ∨
        (spent ∗ firstClaimResult l g i bs early key own k1 k2 roster dq m sp out finish ok)) }} := by
  wp_start as ⟨#ready,#atomic,items,gate⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_if_destruct
  · contradiction
  wp_apply take $$ [$gate] as %old taken
  cases old
  rotate_left
  · wp_auto
    iapply HΦ
    iframe items
    ileft
    simp only [ite_true] at *
    iframe
    ipureintro
    exact ⟨True.intro,True.intro,True.intro⟩
  simp only [Bool.false_eq_true,ite_false] at *
  icases taken with ⟨flag,data⟩
  iunfold reservationData at data
  icases data with ⟨saved,pair,first,second⟩
  wp_auto
  wp_apply wp_parseScalar bs len as %d %ok %parsed
  ihave cleared : reservationData l key own (zero_val scalar) (zero_val scalar) $$ [saved pair first second]
  · iunfold reservationData; iframe
  unfold Parsed at parsed
  split at parsed
  rotate_left
  · rename_i bad
    obtain ⟨rfl,_⟩ := parsed
    wp_auto
    iapply HΦ
    iframe items
    iright
    iunfold firstClaimResult
    iframe
    simp [bad]
    isplitr <;> itrivial
  rename_i small
  obtain ⟨rfl,size,value⟩ := parsed
  have hd : Encodes d (wideValue bs) :=
    ⟨size,show decodeWords d < p from value.symm ▸ Nat.lt_trans small (by decide : n < p),value⟩
  have zero : Encodes (zero_val scalar) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := scalar.ty) (V := scalar) d (zero_val scalar))
  wp_auto
  ihave %gn := typedPointsto_not_null _ _ _ $$ g
  iStructNamed g
  wp_if_destruct
  · have z := (hd.equal zero).mp rfl
    iapply HΦ
    iframe items
    iright
    iunfold firstClaimResult
    iframe
    simp [z]
    isplitr <;> itrivial
  have nz := mt (hd.equal zero).mpr Hif
  wp_if_destruct
  · have neg : ¬0 ≤ sint.Z i := by word
    iapply HΦ
    iframe items
    iright
    iunfold firstClaimResult
    iframe
    simp [neg]
    isplitr <;> itrivial
  have lo : 0 ≤ sint.Z i := by word
  ihave %dims := ownSlice_len _ _ _ $$ items
  have eq : roster.length = (sint.Z g.keys'.len).toNat := dims.1
  wp_if_destruct
  · have past : roster.length ≤ (sint.Z i).toNat := by word
    iapply HΦ
    iframe items
    iright
    iunfold firstClaimResult
    iframe
    simp [List.getElem?_eq_none past]
    isplitr <;> itrivial
  have hi : sint.Z i < sint.Z g.keys'.len := by word
  have inside : (sint.Z i).toNat < roster.length := by omega
  let expected := roster[(sint.Z i).toNat]
  have slot : roster[(sint.Z i).toNat]? = some expected := List.getElem?_eq_getElem inside
  rw [ite_eq_left (And.intro lo hi)]
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 66 go.byte) (V := GoArray w8 66) expected key)
  iunfold reservationData at cleared
  icases cleared with ⟨saved,pair,first,second⟩
  ihave %width := array_len _ _ _ _ $$ saved
  wp_apply wp_load_slice_index g.keys' _ roster dq expected lo $$ [items] as items
  · iframe; ipureintro; exact slot
  wp_if_destruct
  rotate_left
  · iapply HΦ
    iframe items
    iright
    iunfold firstClaimResult
    iunfold reservationData
    iframe
    simp [slot,Hif]
    isplitr <;> itrivial
  have same : expected = key := Hif
  rw [same] at slot
  wp_method_call
  ihave group : (g_ptr ↦ g : IProp GF) $$ [suite keys weights list pk message tweak]
  · iapply typedPointsto_combine _ _ _ gn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_auto
  have cd : CanonicalScalar d := ⟨size,by rw [value]; exact small⟩
  wp_apply wp_sign_once g i d k1 k2 own early roster dq m key (by omega)
    lo hi slot cd c1 c2 sp hid primitive expand32 convert32 convert66 $$ [$ready $atomic] as %f ⟨%live,calls⟩
  iapply HΦ
  iframe items
  iright
  iunfold firstClaimResult
  iunfold reservationData
  simp only [ite_true,value] at *
  iframe
  ipureintro
  exact ⟨by simp [small,nz,lo,slot],True.intro,live⟩

-- Claim checks the saved key against the selected slot. It tests the
-- supplied scalar for validity but does not derive its public key.
theorem wp_claim_first (l : Loc) (present : l ≠ Loc.null) (g : SigningGroup)
    (i : w64) (bs : List w8) (early : Bool) (len : bs.length = 66)
    (key : GoArray w8 66) (own : PublicNonce) (k1 k2 : scalar)
    (c1 : CanonicalScalar k1) (c2 : CanonicalScalar k2)
    (roster : List (GoArray w8 66)) (dq : DFrac) (m : List w8)
    (sp : Spec.Profile) (hid : transcriptBytes g.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [DecidableEq PublicNonce] [go.IsStrictlyComparable PublicNonce.ty PublicNonce]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]
    [go.IsStrictlyComparable scalar.ty scalar] :
    {{ curveReady (GF := GF) ∗ isPkgInit pkg_id.sync.atomic ∗ g.keys' ↦*{dq} roster ∗
      ownBool l.[Reservation, go!"used"] (DFrac.own 1) false ∗ reservationData l key own k1 k2 }}
      (App (App (App (App (Val (l @!! go.GoType.PointerType Reservation.ty @!! go!"Claim"))
        (Val #g)) (Val #i)) (Val #(array.mk 66 bs))) (Val #early))
    {{ (out : PublicNonce) (finish : GoFunc) (ok : Bool), RET (PairV (PairV #out #finish) #ok);
      g.keys' ↦*{dq} roster ∗ ownBool l.[Reservation, go!"used"] (DFrac.own 1) true ∗
      reservationData l key own (zero_val scalar) (zero_val scalar) ∗
      ⌜ok = true ↔ wideValue bs < n ∧ wideValue bs ≠ 0 ∧ 0 ≤ sint.Z i ∧
        roster[(sint.Z i).toNat]? = some key⌝ ∗
      if ok then ⌜out = own ∧ finish ≠ func.nil⌝ ∗ NonceCalls finish sp g i early m key own
          roster dq (wideValue bs) (decodeWords k1) (decodeWords k2)
      else ⌜out = zero_val PublicNonce ∧ finish = func.nil⌝ }} := by
  wp_start_folded as ⟨#ready,#atomic,items,flag,data⟩
  let gate := iprop(ownBool l.[Reservation, go!"used"] (DFrac.own 1) false ∗
    reservationData l key own k1 k2 : IProp GF)
  let spent := ownBool (GF := GF) l.[Reservation, go!"used"] (DFrac.own 1) true
  have take : {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ gate }}
      (App (Val (l.[Reservation, go!"used"] @!! go.GoType.PointerType Bool'.ty @!! go!"Swap"))
        (Val #true))
      {{ (old : Bool), RET #old; if old then False else spent ∗ reservationData l key own k1 k2 }} := by
    wp_start_folded as ⟨flag,data⟩
    wp_apply wp_nonce_swap_owned _ false $$ [$flag] as flag
    iapply HΦ
    simp only [Bool.false_eq_true,ite_false,spent]
    iframe
  wp_apply wp_claim_core l present g i bs early len key own k1 k2 c1 c2 roster dq m sp hid
    primitive expand32 convert32 convert66 gate iprop(False) spent take $$ [$ready $atomic $items flag data]
    as %out %f %ok ⟨items,result⟩
  · dsimp [gate]; iframe
  icases result with (⟨%bad,-⟩ | ⟨flag,res⟩)
  · contradiction
  iapply HΦ
  iunfold firstClaimResult at res
  iframe

-- The invariant transfers the reservation cells to the caller that saw
-- the unset flag. All other callers return the empty result.
theorem wp_claim_shared (l : Loc) (present : l ≠ Loc.null) (g : SigningGroup)
    (i : w64) (bs : List w8) (early : Bool) (len : bs.length = 66)
    (key : GoArray w8 66) (own : PublicNonce) (k1 k2 : scalar)
    (c1 : CanonicalScalar k1) (c2 : CanonicalScalar k2)
    (roster : List (GoArray w8 66)) (dq : DFrac) (m : List w8)
    (sp : Spec.Profile) (hid : transcriptBytes g.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [DecidableEq PublicNonce] [go.IsStrictlyComparable PublicNonce.ty PublicNonce]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]
    [go.IsStrictlyComparable scalar.ty scalar] :
    {{ curveReady (GF := GF) ∗ isPkgInit pkg_id.sync.atomic ∗ g.keys' ↦*{dq} roster ∗
      inv nroot (nonceGuard l.[Reservation, go!"used"] (reservationData l key own k1 k2)) }}
      (App (App (App (App (Val (l @!! go.GoType.PointerType Reservation.ty @!! go!"Claim"))
        (Val #g)) (Val #i)) (Val #(array.mk 66 bs))) (Val #early))
    {{ (out : PublicNonce) (finish : GoFunc) (ok : Bool), RET (PairV (PairV #out #finish) #ok);
      g.keys' ↦*{dq} roster ∗ (⌜out = zero_val PublicNonce ∧ finish = func.nil ∧ ok = false⌝ ∨
        firstClaimResult l g i bs early key own k1 k2 roster dq m sp out finish ok) }} := by
  wp_start_folded as ⟨#ready,#atomic,items,#access⟩
  let permission := reservationData (GF := GF) l key own k1 k2
  let gate := inv nroot (nonceGuard l.[Reservation, go!"used"] permission)
  have take : {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ gate }}
      (App (Val (l.[Reservation, go!"used"] @!! go.GoType.PointerType Bool'.ty @!! go!"Swap"))
        (Val #true))
      {{ (old : Bool), RET #old; if old then True else True ∗ permission }} := by
    wp_start_folded as #gate
    wp_apply wp_claim_nonce _ permission $$ [$gate] as %old token
    iapply HΦ
    cases old <;> simp only [Bool.false_eq_true,ite_false,ite_true] at *
    · iframe
    itrivial
  wp_apply wp_claim_core l present g i bs early len key own k1 k2 c1 c2 roster dq m sp hid
    primitive expand32 convert32 convert66 gate iprop(True) iprop(True) take $$ [$ready $atomic $items $access]
    as %out %f %ok ⟨items,result⟩
  iapply HΦ
  iframe items
  icases result with (⟨-,bad⟩ | ⟨-,res⟩)
  · ileft; iexact bad
  iright; iexact res

end

-- At most one caller owns the cleared scalar slots. The first limb
-- alone suffices to rule out two separate copies of the result.
omit package_sem [go.IsStrictlyComparable field.ty field] in
theorem reservation_exclusive (l : Loc) (key key2 : GoArray w8 66) (own own2 : PublicNonce) :
    reservationData (GF := GF) l key own (zero_val scalar) (zero_val scalar) ∗
    reservationData l key2 own2 (zero_val scalar) (zero_val scalar) ⊢ False := by
  unfold reservationData
  iintro ⟨⟨-,-,one,-⟩,⟨-,-,two,-⟩⟩
  icases array_acc _ 0 _ 9 (zero_val scalar) (W64 0) (by decide) rfl $$ one with ⟨a,-⟩
  icases array_acc _ 0 _ 9 (zero_val scalar) (W64 0) (by decide) rfl $$ two with ⟨b,-⟩
  icases typedPointsto_split _ _ _ $$ a with a
  icases typedPointsto_split _ _ _ $$ b with b
  simp only [typedPointstoDef_w64]
  rw [show natBytes 8 (W64 0).toNat = W8 0 :: natBytes 7 0 by rfl]
  simp only [bytesPointsto]
  icases a with ⟨a,-⟩
  icases b with ⟨b,-⟩
  icombine a b gives %invalid
  exact absurd (DFrac.valid_op_own invalid.1) (by simp)

-- The two expansion labels distinguish a reservation from either Start
-- transcript. Neither the group nor a message has been selected yet.
def reservedScalar (sp : Spec.Profile) (label : String) (fresh : GoArray w8 32)
    (bs : List w8) (pk : GoArray w8 66) :=
  Spec.hash sp label ([fresh.arr,bs,pk.arr].map transcriptBytes)

def ReserveResult (sp : Spec.Profile) (fresh : GoArray w8 32) (bs : List w8)
    (l : Loc) (ok : Bool) : IProp GF :=
  let reject := iprop(⌜l = Loc.null ∧ ok = false⌝ : IProp GF)
  if wideValue bs < n ∧ wideValue bs ≠ 0 ∧ (Triple.accumulate (wideValue bs) 105).z ≠ 0 then
    iprop(∃ pk : GoArray w8 66, ⌜Packed (Triple.accumulate (wideValue bs) 105) pk true⌝ ∗
      (let x := reservedScalar sp "musig/early/nonce1" fresh bs pk
       let y := reservedScalar sp "musig/early/nonce2" fresh bs pk
       if (Triple.accumulate x 105).z = 0 ∨ (Triple.accumulate y 105).z = 0 then reject
       else iprop(∃ (own : PublicNonce) (k1 k2 : scalar),
         ⌜l ≠ Loc.null ∧ ok = true ∧ Packed (Triple.accumulate x 105) own.First' true ∧
           Packed (Triple.accumulate y 105) own.Second' true ∧ CanonicalScalar k1 ∧
           CanonicalScalar k2 ∧ decodeWords k1 = x ∧ decodeWords k2 = y⌝ ∗
         ownBool l.[Reservation, go!"used"] (DFrac.own 1) false ∗ reservationData l pk own k1 k2)))
  else reject

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
private theorem packed_failed {q : Triple} {a : GoArray w8 66} {ok : Bool} (h : Packed q a ok) :
    q.z = 0 ↔ ok = false := by
  unfold Packed at h
  split at h <;> simp_all

theorem wp_reserve (pr : github_com.roasbeef.libp521.internal.curve.Profile) (sp : Spec.Profile)
    (bs : List w8) (len : bs.length = 66)
    (fresh : GoArray w8 32) (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 66))
    (convert66 : SliceArraySpec (GF := GF) 66) [go.IsStrictlyComparable scalar.ty scalar] :
    {{ curveReady (GF := GF) }}
      (App (App (Val (pr @!! Profile.ty @!! go!"Reserve")) (Val #(array.mk 66 bs))) (Val #fresh))
    {{ (l : Loc) (ok : Bool), RET (PairV #l #ok); ReserveResult sp fresh bs l ok }} := by
  wp_start as #ready
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_PublicKey bs len $$ ready as %sec %valid %enc
  cases valid
  · wp_auto
    iapply HΦ
    iunfold ReserveResult
    split
    · rename_i good
      rw [ite_eq_left ⟨good.1,good.2.1⟩,Compressed,ite_eq_right good.2.2] at enc
      exact False.elim (Bool.false_ne_true enc.1)
    ipureintro
    exact ⟨rfl,rfl⟩
  wp_auto
  split at enc
  rotate_left
  · exact False.elim ((by decide : true ≠ false) enc.1)
  rename_i good
  let pk := array.mk 66 (packedSEC sec.arr)
  have packed : Packed (Triple.accumulate (wideValue bs) 105) pk true := packedSEC_compressed enc
  have finite : (Triple.accumulate (wideValue bs) 105).z ≠ 0 := by
    intro bad
    rw [Compressed,ite_eq_left bad] at enc
    exact (by decide : true ≠ false) enc.1
  have plen : sec.arr.length = 67 := by
    rw [Compressed,ite_eq_right finite] at enc
    have size := congrArg Array.size enc.2
    simpa [be] using size
  wp_apply wp_Pack sec.arr plen convert66
  let fs := slice.mk fresh_ptr (W64 32) (W64 32)
  let ds := slice.mk secret_ptr (W64 66) (W64 66)
  let ks := slice.mk pk_ptr (W64 66) (W64 66)
  simp only [show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0,
    show W64 32 - W64 0 = W64 32 by rfl, show W64 66 - W64 0 = W64 66 by rfl]
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [fs,ds,ks]
  isplitr
  · ipureintro; rfl
  iintro %loc ⟨headers,-⟩
  ihave %hf := array_len _ _ _ _ $$ fresh
  ihave %hk := array_len _ _ _ _ $$ pk
  ihave fb := slice_array fresh_ptr 32 fresh (by omega) $$ fresh
  ihave db := slice_array secret_ptr 66 (array.mk 66 bs) (by simp [len]) $$ secret
  ihave kb := slice_array pk_ptr 66 pk (by change (packedSEC sec.arr).length < _; omega) $$ pk
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_hashScalar pr sp (go!"musig/early/nonce1") "musig/early/nonce1"
    _ [fs,ds,ks] [fresh.arr,bs,pk.arr] (DFrac.own 1) (DFrac.own 1) rfl hid (by decide)
    primitive convert66 $$ [headers fb db kb] as %k1 ⟨-,inputs,%h1⟩
  · iframe
    simp only [List.zip_cons_cons,List.zip_nil_left]
    iframe
    iapply BigSepL.bigSepL_nil.2
    iempintro
  simp only [show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0,
    show W64 32 - W64 0 = W64 32 by rfl, show W64 66 - W64 0 = W64 66 by rfl]
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [fs,ds,ks]
  isplitr
  · ipureintro; rfl
  iintro %loc2 ⟨headers,-⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_hashScalar pr sp (go!"musig/early/nonce2") "musig/early/nonce2"
    _ [fs,ds,ks] [fresh.arr,bs,pk.arr] (DFrac.own 1) (DFrac.own 1) rfl hid (by decide)
    primitive convert66 $$ [$headers inputs] as %k2 ⟨-,inputs,%h2⟩
  · simp only [List.zip_cons_cons,List.zip_nil_left] at *
    iexact inputs
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨kb,-⟩
  ihave publicKey : (pk_ptr ↦ pk : IProp GF) $$ [kb]
  · simp only [ownSlice_unseal,ownSliceDef] at *
    icases kb with (%bad | ⟨data,-⟩)
    · have h := congrArg (fun x : GoSlice => x.len) bad.1
      exact False.elim ((by decide : W64 66 ≠ W64 0) h)
    rw [show sint.Z ks.len = 66 by rfl,show ks.ptr = pk_ptr by rfl]
    iexact data
  obtain ⟨xs⟩ := k1
  obtain ⟨ys⟩ := k2
  wp_apply wp_mulBase_ready xs h1.1 $$ ready as %u %hu
  wp_apply wp_packed u _ hu convert66 as %a %first %ha
  wp_apply wp_mulBase_ready ys h2.1 $$ ready as %v %hv
  wp_apply wp_packed v _ hv convert66 as %b %second %hb
  rw [h1.2] at ha
  rw [h2.2] at hb
  cases first <;> cases second <;> wp_auto
  all_goals
    iapply HΦ
    iunfold ReserveResult
    rw [ite_eq_left ⟨good.1,good.2,finite⟩]
    iexists pk
    isplitr
    · ipureintro; exact packed
    simp only [reservedScalar]
  all_goals
    simp only [packed_failed ha,packed_failed hb,or_true,true_or,ite_true,reduceCtorEq,false_or,ite_false]
    try ipureintro; trivial
  ihave %present := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  iexists (PublicNonce.mk a b), (array.mk 9 xs), (array.mk 9 ys)
  isplitr
  · ipureintro
    refine ⟨present,True.intro,ha,hb,⟨h1.1,?_⟩,⟨h2.1,?_⟩,h1.2,h2.2⟩
    · rw [h1.2]; exact Nat.mod_lt _ (by decide)
    · rw [h2.2]; exact Nat.mod_lt _ (by decide)
  iunfold reservationData
  iframe
  simp only [ownBool_unseal,ownBoolDef,b32w,Bool.false_eq_true,ite_false]
  rw [show ({ «_#0'» := zero_val _, v' := W32 0 } : Bool') = zero_val Bool' by rfl]
  iexact used

end
end Perennial

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr.musig2
open github_com.roasbeef.libp521.internal.curve (Reservation PublicNonce field scalar)
open P521 P521.Spec

set_option maxHeartbeats 22000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

-- Keep the existing sequence before appending this option's tweaks.
theorem wp_with_tweaks (tweaks : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 }}
      (App (Val (@! WithTweaks)) (Val #tweaks))
    {{ (f : GoFunc), RET #f; □ ∀ (l : Loc) (o : contextOptions)
      (xs ys : List (GoArray w8 66)) (dq : DFrac) (Φ : val → IProp GF),
      l ↦ o -∗ o.tweaks' ↦* xs -∗ ownSliceCap (GoArray w8 66) o.tweaks' (DFrac.own 1) -∗
      tweaks ↦*{dq} ys -∗ ▷ (∀ dst : GoSlice, l ↦ contextOptions.mk o.keys' dst -∗
        dst ↦* (xs ++ ys) -∗ ownSliceCap (GoArray w8 66) dst (DFrac.own 1) -∗
        tweaks ↦*{dq} ys -∗ Φ #()) -∗ WP (App (Val #f) (Val #l)) {{ Φ }} }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist tweaks
  imodintro
  iapply HΦ
  imodintro
  iintro %l %o %xs %ys %dq %post dst old cap src cont
  ihave %hl := typedPointsto_not_null _ _ _ $$ dst
  iStructNamed dst
  wp_auto
  wp_apply wp_slice_append (st := go.SliceType (go.ArrayType 66 go.byte))
    _ xs _ ys dq $$ [$old $cap $src] as %out ⟨new,cap,src⟩
  iapply cont $$ %out [keys tweaks] new cap src
  iapply typedPointsto_combine _ _ _ hl
  simp only [TypedPointsto.typedPointstoDef]
  iframe

-- A nil or repeated option installs a non-nil handle with a nil reservation.
-- Its Claim therefore fails even when the previous option was valid.
theorem wp_pre_generated_nonce (p : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 }}
      (App (Val (@! WithPreGeneratedNonce)) (Val #p))
    {{ (f : GoFunc), RET #f; □ ∀ (l : Loc) (o : sessionOptions) (Φ : val → IProp GF),
      l ↦ o -∗ ▷ (∀ q : Loc, l ↦ sessionOptions.mk o.msg' o.r' q -∗
        (if p = Loc.null ∨ o.pair' ≠ Loc.null then q ↦ Nonces.mk Loc.null else ⌜q = p⌝) -∗
        Φ #()) -∗ WP (App (Val #f) (Val #l)) {{ Φ }} }} := by
  wp_start
  iapply wp_fupd
  wp_auto
  ipersist pair
  imodintro
  iapply HΦ
  imodintro
  iintro %l %o %post dst cont
  ihave %hl := typedPointsto_not_null _ _ _ $$ dst
  iStructNamed dst
  wp_auto
  wp_if_destruct
  rotate_left
  have live : p ≠ Loc.null := Hif
  wp_if_destruct
  · iapply cont $$ %p [msg r pair] []
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    simp [live,Hif]
    itrivial
  all_goals
    iapply cont $$ %«$r0_ptr» [msg r pair] [«$r0»]
    · iapply typedPointsto_combine _ _ _ hl
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    first | simp [Hif] | simp
    iexact «$r0»

-- Reading the handle does not require either scalar or the atomic flag.
theorem wp_reserved_public_nonce (l r : Loc) (dq : DFrac) (xs ys : List w8)
    (hx : xs.length = 66) (hy : ys.length = 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit pkg_id.github_com.roasbeef.libp521.internal.curve ∗ l ↦ Nonces.mk r ∗
      r.[Reservation, go!"own"] ↦{dq} PublicNonce.mk (array.mk 66 xs) (array.mk 66 ys) }}
      (App (Val (l @!! go.GoType.PointerType Nonces.ty @!! go!"PublicNonce")) (Val #()))
    {{ RET #(array.mk 132 (xs ++ ys)); l ↦ Nonces.mk r ∗
      r.[Reservation, go!"own"] ↦{dq} PublicNonce.mk (array.mk 66 xs) (array.mk 66 ys) }} := by
  wp_start as ⟨handle,own⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ handle
  iStructNamed handle
  irename pair => ptr
  wp_auto
  wp_apply wp_reservation_public r _ dq $$ [$own] as own
  iStructNamed pair
  let first := pair_ptr.[PublicNonce, go!"First"]
  let second := pair_ptr.[PublicNonce, go!"Second"]
  let dst := slice.mk buf_ptr (W64 132) (W64 132)
  let zeros := List.replicate 66 (zero_val w8)
  let left := slice.slice dst w8 (W64 0) (W64 66)
  let right := slice.slice dst w8 (W64 66) (W64 132)
  have limit : 0 ≤ sint.Z (W64 66) ∧ sint.Z (W64 66) ≤ 132 := by decide
  ihave bytes := slice_array buf_ptr 132 (zero_val (GoArray w8 132)) (by decide) $$ buf
  ihave src := slice_array first 66 (array.mk 66 xs) (by simp [hx]) $$ First
  rw [show (zero_val (GoArray w8 132)).arr = zeros ++ zeros by rfl]
  icases (ownSlice_split_all (W64 66) dst (DFrac.own 1)
    (zeros ++ zeros) limit).1 $$ bytes with ⟨head,tail⟩
  rw [show (zeros ++ zeros).take (sint.nat (W64 66)) = zeros by rfl,
    show (zeros ++ zeros).drop (sint.nat (W64 66)) = zeros by rfl]
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 0)) buf_ptr) (W64 66-W64 0)
      (W64 132-W64 0) = left by rfl,
    show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0, show W64 66 - W64 0 = W64 66 by rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) left zeros _ xs (DFrac.own 1)
    $$ [$head $src] as %n1 ⟨%hn1,head,-⟩
  ihave encoded := slice_array second 66 (array.mk 66 ys) (by simp [hy]) $$ Second
  rw [show slice.mk (arrayIndexRef w8 (sint.Z (W64 66)) buf_ptr) (W64 132-W64 66)
      (W64 132-W64 66) = right by rfl,
    show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0, show W64 66 - W64 0 = W64 66 by rfl]
  wp_apply wp_slice_copy (st := go.SliceType go.byte) right zeros _ ys (DFrac.own 1)
    $$ [$tail $encoded] as %n2 ⟨%hn2,tail,-⟩
  have len : zeros.length = 66 := List.length_replicate
  rw [len,hx,hy,List.take_of_length_le (Nat.le_of_eq hx),
    List.take_of_length_le (Nat.le_of_eq hy),List.drop_of_length_le (Nat.le_of_eq len),
    List.append_nil,List.append_nil]
  ihave joined : (dst ↦* (xs ++ ys) : IProp GF) $$ [head tail]
  · iapply (ownSlice_split_all (W64 66) dst (DFrac.own 1) (xs ++ ys) limit).2
    rw [show sint.nat (W64 66) = xs.length by rw [hx]; rfl,
      List.take_left,List.drop_left]
    iframe
  rw [ownSlice_unseal]
  iunfold ownSliceDef at joined
  icases joined with (nil | ⟨out,_⟩)
  · icases nil with %h
    have e := congrArg (fun s : GoSlice => s.len) h.1
    exact False.elim ((by decide : W64 132 ≠ W64 0) e)
  rw [show sint.Z dst.len = 132 by rfl]
  wp_auto
  iapply HΦ
  iframe
  iapply typedPointsto_combine _ _ _ hl
  simp only [TypedPointsto.typedPointstoDef]
  iframe
theorem wp_gen_nonces_missing (p : Loc) (rand : io.Reader)
    (missing : p = Loc.null ∨ rand = interface.nil) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 }}
      (App (App (Val (@! GenNonces)) (Val #p)) (Val #rand))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      parseFailure l err (go!"signing key and nonce reader required") }} := by
  wp_start
  wp_auto
  wp_if_destruct
  rotate_left
  have absent := missing.resolve_left Hif
  subst rand
  wp_auto
  all_goals
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
    iapply HΦ
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩

-- ReadFull determines the exact bytes entering both early transcripts.
-- An input error passes through unchanged and never reaches Reserve.
theorem wp_gen_nonces (p : Loc) (key : PrivateKey) (src : GoInterfaceOk)
    (expand66 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 66))
    (convert66 : SliceArraySpec (GF := GF) 66)
    (Pre : List w8 → Nat → Prop) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (start : List w8)
    (eof : GoInterface) (unexpected : GoInterfaceOk)
    (allowed : ∀ ys : List w8, ys.length < 32 → Pre (start ++ ys) (32 - ys.length))
    [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar] :
    {{ musigReady (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗
      isPkgInit (PROP := IProp GF) pkg_id.io ∗ p ↦ key ∗ io.readerOk src Pre S E ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ (interface.ok unexpected) ∗ S start }}
      (App (App (Val (@! GenNonces)) (Val #p)) (Val #(interface.ok src)))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); p ↦ key ∗
      ∃ (ys : List w8) (readErr : GoInterface),
        S (start ++ ys) ∗ io.readFullRes E eof (interface.ok unexpected) start ys 32 readErr ∗
        if readErr = interface.nil then ∃ (r : Loc) (ok : Bool),
          ReserveResult Spec.shake (array.mk 32 ys) key.key'.arr r ok ∗
          if ok then l ↦ Nonces.mk r ∗ ⌜err = interface.nil⌝
          else parseFailure l err (go!"nonce generation failed")
        else ⌜l = Loc.null ∧ err = readErr⌝ }} := by
  wp_start as ⟨#ready,#keyPkg,#ioPkg,priv,#read,#eof,#unexpected,state⟩
  iunfold musigReady at ready
  icases ready with ⟨#pkg,#curve⟩
  ihave #init : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at curve
    icases curve with ⟨init,_⟩
    iexact init
  ihave %present := typedPointsto_not_null _ _ _ $$ priv
  wp_auto
  rw [decide_eq_false present]
  wp_auto
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 32 - W64 0 = W64 32 by rfl]
  let zeros := List.replicate 32 (W8 0)
  rw [show zero_val (GoArray w8 32) = array.mk 32 zeros by rfl]
  ihave data := slice_array fresh_ptr 32 (array.mk 32 zeros) (by simp [zeros]) $$ fresh
  wp_apply io.wp_ReadFull src Pre S E start _ zeros eof (interface.ok unexpected) $$
    [$read $eof $unexpected $state $data] as %n %err ⟨%ys,%len,buf,state,#result⟩
  · ipureintro
    exact allowed
  rw [show zeros.length = 32 by rfl]
  cases err
  · rename_i failure
    wp_auto
    iapply HΦ
    iframe priv
    iexists ys, interface.ok failure
    simp only [reduceCtorEq,ite_false]
    iframe result
    iframe
    ipureintro; simp
  ihave %full : (⌜ys.length = 32⌝ : IProp GF) $$ []
  · iunfold io.readFullRes at result
    icases result with (%success | ⟨%e,%bad,_⟩)
    · ipureintro; exact success.1
    exfalso
    by_cases last : e = eof ∧ ys ≠ []
    · have clash := bad.2.2.1 last
      contradiction
    exact bad.2.1 (bad.2.2.2 last).symm
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_private_bytes key as %b ⟨secret,%blen⟩
  ihave %bs := ownSlice_len _ _ _ $$ secret
  have kl : key.key'.arr.length = 66 := by word
  wp_apply convert66 b _ (DFrac.own 1) kl $$ secret as -
  rw [ownSlice_unseal]
  iunfold ownSliceDef at buf
  icases buf with (%bad | ⟨bytes,-⟩)
  · have h := congrArg (fun x : GoSlice => x.len) bad.1
    exact False.elim ((by decide : W64 32 ≠ W64 0) h)
  rw [show sint.Z (W64 32) = 32 by rfl,show zeros.drop ys.length = [] by simp [zeros,full],
      List.append_nil]
  wp_auto
  wp_apply wp_shakeProfile
  wp_apply wp_reserve (internal.curve.Profile.mk (go!"SHAKE256")
    (functions crypto.sha3.SumSHAKE256 [])) Spec.shake key.key'.arr kl (array.mk 32 ys)
    rfl expand66 convert66 $$ curve as %r %ok reservation
  cases ok <;> wp_auto
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
    iapply HΦ
    iframe priv
    iexists ys,interface.nil
    simp only [ite_true]
    iframe result state
    iexists r,false
    simp only [Bool.false_eq_true,ite_false]
    iframe reservation
    iunfold parseFailure
    iexists e
    iframe
    ipureintro; exact ⟨rfl,rfl⟩
  iapply HΦ
  iframe priv
  iexists ys,interface.nil
  simp only [ite_true]
  iframe result state
  iexists r,true
  simp only [ite_true]
  iframe

end
end Perennial
