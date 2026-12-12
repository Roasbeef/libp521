import HashScalar
import Compressed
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

def NonceOutput (k1 k2 : Nat) (out : PublicNonce) (finish : GoFunc) (ok : Bool) :=
  let a := Triple.accumulate k1 105
  let b := Triple.accumulate k2 105
  if a.z = 0 ∨ b.z = 0 then ok = false ∧ out = zero_val PublicNonce ∧ finish = func.nil
  else ok = true ∧ Compressed a out.First' true ∧ Compressed b out.Second' true ∧ finish ≠ func.nil

omit [GooseSemantics] [GooseInterp] go_gctx in
private theorem nonce_failed {k1 k2 : Nat} {a b : GoArray w8 67}
    {first second : Bool}
    (ha : Compressed (Triple.accumulate k1 105) a first)
    (hb : Compressed (Triple.accumulate k2 105) b second) (bad : (first && second) = false) :
    NonceOutput k1 k2 (zero_val PublicNonce) func.nil false := by
  unfold NonceOutput Compressed at *
  split at ha <;> split at hb <;> simp_all

omit [GooseSemantics] [GooseInterp] go_gctx in
private theorem nonce_live {k1 k2 : Nat} {a b : GoArray w8 67} {f : GoFunc}
    (ha : Compressed (Triple.accumulate k1 105) a true)
    (hb : Compressed (Triple.accumulate k2 105) b true) (live : f ≠ func.nil) :
    NonceOutput k1 k2 ⟨a,b⟩ f true := by
  unfold NonceOutput Compressed at *
  split at ha <;> split at hb <;> simp_all

-- Once the secret matches the selected slot, Start must derive both
-- public nonce points or return the empty result. The callback's body
-- has a separate obligation when a signer consumes the nonce.
theorem wp_start_nonces (g : SigningGroup) (i : w64) (bs : List w8)
    (fresh : GoArray w8 32) (early : Bool) (len : bs.length = 66)
    (roster : List (GoArray w8 67)) (dq : DFrac) (m : List w8)
    (small : wideValue bs < n) (nz : wideValue bs ≠ 0) (lo : 0 ≤ sint.Z i)
    (key : GoArray w8 67) (slot : roster[(sint.Z i).toNat]? = some key)
    (matchKey : Compressed (Triple.accumulate (wideValue bs) 105) key true)
    (sp : Spec.Profile) (hid : transcriptBytes g.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 98))
    (convert98 : SliceArraySpec (GF := GF) 98)
    [go.IsStrictlyComparable (go.ArrayType 67 go.byte) (GoArray w8 67)]
    [go.IsStrictlyComparable scalar.ty scalar] :
    {{ curveReady (GF := GF) ∗ g.keys' ↦*{dq} roster ∗ g.message' ↦* m }}
      (App (App (App (App (Val (g @!! SigningGroup.ty @!! go!"Start")) (Val #i))
        (Val #(array.mk 66 bs))) (Val #fresh)) (Val #early))
    {{ (out : PublicNonce) (finish : GoFunc) (ok : Bool), RET (PairV (PairV #out #finish) #ok);
      g.keys' ↦*{dq} roster ∗ g.message' ↦* m ∗
      ⌜let fields := [fresh.arr,bs,key.arr,g.list'.arr,g.pk'.arr]
        let k := fun j => if early then Spec.hash sp ("musig/pre/nonce" ++ j) (fields.map transcriptBytes)
          else Spec.hash sp ("musig/nonce" ++ j) ((fields ++ [m]).map transcriptBytes)
        NonceOutput (k "1") (k "2") out finish ok⌝ }} := by
  wp_start as ⟨#ready,items,msg⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_parseScalar bs len as %d %ok %parsed
  unfold Parsed at parsed
  rw [ite_eq_left small] at parsed
  obtain ⟨rfl,size,value⟩ := parsed
  have le : n < p := by decide
  have hd : Encodes d (wideValue bs) :=
    ⟨size,show decodeWords d < p from value.symm ▸ Nat.lt_trans small le,value⟩
  have zero : Encodes (zero_val scalar) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := scalar.ty) (V := scalar) d (zero_val scalar))
  wp_auto
  iStructNamed g
  irename pk => aggregate
  wp_if_destruct
  · exact False.elim (nz ((hd.equal zero).mp rfl))
  wp_if_destruct
  · exfalso; word
  ihave %dims := ownSlice_len _ _ _ $$ items
  have eq : roster.length = (sint.Z g.keys'.len).toNat := dims.1
  have inside := List.getElem?_eq_some_iff.mp slot
  obtain ⟨bound,_⟩ := inside
  have hi : sint.Z i < sint.Z g.keys'.len := by omega
  wp_if_destruct
  · exfalso; word
  obtain ⟨ds⟩ := d
  wp_apply wp_mulBase_ready ds size $$ ready as %q %hq
  wp_apply wp_compressed q _ hq as %pk %valid %compressed
  rw [value] at compressed
  -- Compression determines all 67 bytes, including the parity prefix.
  have same : valid = true ∧ pk = key := by
    unfold Compressed at *
    split at matchKey
    · simp at matchKey
    rename_i finite
    rw [ite_eq_right finite] at compressed
    refine ⟨compressed.1,?_⟩
    have bytes := congrArg (fun a : Array UInt8 => a.toList.map UInt8.toBitVec)
      (compressed.2.trans matchKey.2.symm)
    simp [Function.comp_def] at bytes
    cases pk; cases key; congr
  obtain ⟨rfl,rfl⟩ := same
  wp_auto
  rw [ite_eq_left (And.intro lo hi)]
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 67 go.byte) (V := GoArray w8 67) pk pk)
  wp_apply wp_load_slice_index g.keys' _ roster dq pk lo $$ [items] as items
  · iframe
    ipureintro
    exact slot
  simp only [show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0,
    show W64 32 - W64 0 = W64 32 by rfl, show W64 66 - W64 0 = W64 66 by rfl,
    show W64 67 - W64 0 = W64 67 by rfl, show W64 64 - W64 0 = W64 64 by rfl]
  let fs := slice.mk fresh_ptr (W64 32) (W64 32)
  let ds' := slice.mk secret_ptr (W64 66) (W64 66)
  let ks := slice.mk pk_ptr (W64 67) (W64 67)
  let ls := slice.mk g_ptr.[SigningGroup, go!"list"] (W64 64) (W64 64)
  let ps := slice.mk g_ptr.[SigningGroup, go!"pk"] (W64 66) (W64 66)
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [fs,ds',ks,ls,ps]
  isplitr
  · ipureintro; rfl
  iintro %loc ⟨headers,cap⟩
  ihave %hf := array_len _ _ _ _ $$ fresh
  ihave %hk := array_len _ _ _ _ $$ pk
  ihave %hl := array_len _ _ _ _ $$ list
  ihave %hp := array_len _ _ _ _ $$ aggregate
  change (64 : Int) = ↑g.list'.arr.length at hl
  change (66 : Int) = ↑g.pk'.arr.length at hp
  ihave fb := slice_array fresh_ptr 32 fresh (by omega) $$ fresh
  ihave db := slice_array secret_ptr 66 (array.mk 66 bs) (by simp [len]) $$ secret
  ihave kb := slice_array pk_ptr 67 pk (by omega) $$ pk
  ihave lb := slice_array g_ptr.[SigningGroup, go!"list"] 64 g.list' (by omega) $$ list
  ihave pb := slice_array g_ptr.[SigningGroup, go!"pk"] 66 g.pk' (by omega) $$ aggregate

  -- Both hashes read the same fields. Only the ordinary path appends
  -- the message header, even when it describes an empty slice.
  cases early
  case' false =>
    wp_auto
    wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [g.message']
    isplitr
    · ipureintro; rfl
    iintro %src ⟨extra,-⟩
    wp_apply wp_slice_append (st := go.SliceType (go.SliceType go.byte)) _ [fs,ds',ks,ls,ps]
      _ [g.message'] (DFrac.own 1) $$ [$headers $cap $extra] as %parts ⟨headers,-,-⟩
    wp_method_call
    wp_auto
    wp_apply wp_hashScalar g.suite' sp (go!"musig/nonce" ++ go!"1") "musig/nonce1"
      _ [fs,ds',ks,ls,ps,g.message'] [fresh.arr,bs,pk.arr,g.list'.arr,g.pk'.arr,m]
      (DFrac.own 1) (DFrac.own 1) rfl hid (by decide) primitive convert98
      $$ [headers fb db kb lb pb msg] as %k1 ⟨headers,inputs,%h1⟩
    · iframe
      simp only [List.zip_cons_cons,List.zip_nil_left]
      iframe
      iapply BigSepL.bigSepL_nil.2
      iempintro
    wp_method_call
    wp_auto
    wp_apply wp_hashScalar g.suite' sp (go!"musig/nonce" ++ go!"2") "musig/nonce2"
      _ [fs,ds',ks,ls,ps,g.message'] [fresh.arr,bs,pk.arr,g.list'.arr,g.pk'.arr,m]
      (DFrac.own 1) (DFrac.own 1) rfl hid (by decide) primitive convert98
      $$ [$headers inputs] as %k2 ⟨-,inputs,%h2⟩
    · simp only [List.zip_cons_cons,List.zip_nil_left] at *
      iexact inputs
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨msg,-⟩
  case' true =>
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_hashScalar g.suite' sp (go!"musig/pre/nonce" ++ go!"1") "musig/pre/nonce1"
      _ [fs,ds',ks,ls,ps] [fresh.arr,bs,pk.arr,g.list'.arr,g.pk'.arr]
      (DFrac.own 1) (DFrac.own 1) rfl hid (by decide) primitive convert98
      $$ [headers fb db kb lb pb] as %k1 ⟨headers,inputs,%h1⟩
    · iframe
      simp only [List.zip_cons_cons,List.zip_nil_left]
      iframe
      iapply BigSepL.bigSepL_nil.2
      iempintro
    wp_method_call
    wp_auto
    wp_apply wp_hashScalar g.suite' sp (go!"musig/pre/nonce" ++ go!"2") "musig/pre/nonce2"
      _ [fs,ds',ks,ls,ps] [fresh.arr,bs,pk.arr,g.list'.arr,g.pk'.arr]
      (DFrac.own 1) (DFrac.own 1) rfl hid (by decide) primitive convert98
      $$ [$headers inputs] as %k2 ⟨-,-,%h2⟩
    · simp only [List.zip_cons_cons,List.zip_nil_left] at *
      iexact inputs

  -- After expansion the two branches execute the same curve operations.
  all_goals
    obtain ⟨xs⟩ := k1
    obtain ⟨ys⟩ := k2
    wp_apply wp_mulBase_ready xs h1.1 $$ ready as %u %hu
    wp_apply wp_compressed u _ hu as %a %first %ha
    wp_apply wp_mulBase_ready ys h2.1 $$ ready as %v %hv
    wp_apply wp_compressed v _ hv as %b %second %hb
    rw [h1.2] at ha
    rw [h2.2] at hb
    cases first <;> cases second <;> wp_auto
  all_goals
    iapply HΦ
    iframe
    ipureintro
    first
    | exact nonce_failed ha hb rfl
    | exact nonce_live ha hb (by intro h; cases h)

end
end Perennial
