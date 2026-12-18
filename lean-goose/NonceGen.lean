import Combine
import BindMessage
import NonceGuard
import HashScalar
import PackedPoint
import ParseScalar
import Initialize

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
variable [go.IsStrictlyComparable field.ty field]

def NonceOutput (k1 k2 : Nat) (out : PublicNonce) (finish : GoFunc) (ok : Bool) :=
  let a := Triple.accumulate k1 105
  let b := Triple.accumulate k2 105
  if a.z = 0 ∨ b.z = 0 then ok = false ∧ out = zero_val PublicNonce ∧ finish = func.nil
  else ok = true ∧ Packed a out.First' true ∧ Packed b out.Second' true ∧ finish ≠ func.nil

omit [GooseSemantics] [GooseInterp] go_gctx in
private theorem nonce_failed {k1 k2 : Nat} {a b : GoArray w8 66}
    {first second : Bool}
    (ha : Packed (Triple.accumulate k1 105) a first)
    (hb : Packed (Triple.accumulate k2 105) b second) (bad : (first && second) = false) :
    NonceOutput k1 k2 (zero_val PublicNonce) func.nil false := by
  unfold NonceOutput Packed at *
  split at ha <;> split at hb <;> simp_all

omit [GooseSemantics] [GooseInterp] go_gctx in
private theorem nonce_live {k1 k2 : Nat} {a b : GoArray w8 66} {f : GoFunc}
    (ha : Packed (Triple.accumulate k1 105) a true)
    (hb : Packed (Triple.accumulate k2 105) b true) (live : f ≠ func.nil) :
    NonceOutput k1 k2 ⟨a,b⟩ f true := by
  unfold NonceOutput Packed at *
  split at ha <;> split at hb <;> simp_all

open sync.atomic

variable [atomic_sem : sync.atomic.Assumptions]

-- Each later call returns before reading either slice. It preserves
-- ownership of the set flag, so we can repeat this argument.
def ReuseRejected (f : GoFunc) (used : Loc) : IProp GF :=
  iprop(□ ∀ (ns msg : GoSlice) (Φ : val → IProp GF),
    ownBool used (DFrac.own 1) true -∗
    ▷ (ownBool used (DFrac.own 1) true -∗ Φ (PairV #(zero_val (GoArray w8 66)) #false)) -∗
      WP (App (App (Val #f) (Val #ns)) (Val #msg)) {{ Φ }})

variable [DecidableEq PublicNonce]

-- The first caller must supply the local commitment in the same
-- slot. Only the preprocessed path can bind a new message.
def FinishResult (sp : Spec.Profile) (g : SigningGroup) (i : w64) (early : Bool)
    (m supplied : List w8) (key : GoArray w8 66) (own : PublicNonce)
    (ns : List PublicNonce) (w : scalar) (d k1 k2 : Nat)
    (out : GoArray w8 66) (ok : Bool) : Prop :=
  let fail := ok = false ∧ out = zero_val (GoArray w8 66)
  if ns.length = (sint.Z g.keys'.len).toNat ∧ ns[sint.nat i]? = some own ∧
      (early = true ∨ supplied = m) then
    ∃ t valid, RoundResult sp g supplied (sumNonces ns) t valid ∧
      let z := response ((k1 + decodeWords t.b' * k2) % n)
        (decodeWords t.e') (decodeWords w * d)
      if valid = true ∧ partialEquation (readPoint key) (readPoint own.First')
          (readPoint own.Second') z (decodeWords t.b') (decodeWords t.e')
          (decodeWords w) = true then
        ok = true ∧ transcriptBytes out.arr = be 66 z
      else fail
  else fail

-- Give the caller the freshly allocated flag and the specification
-- of the exact closure returned by Start. The first call consumes
-- ownership of the unset flag on every exit.
def NonceCalls (f : GoFunc) (sp : Spec.Profile) (g : SigningGroup) (i : w64)
    (early : Bool) (m : List w8) (key : GoArray w8 66) (own : PublicNonce)
    (roster : List (GoArray w8 66)) (dq : DFrac) (d k1 k2 : Nat) : IProp GF :=
  iprop(∃ used : Loc, ownBool used (DFrac.own 1) false ∗ ReuseRejected f used ∗
    ∀ (ns msg : GoSlice) (xs : List PublicNonce) (supplied : List w8) (ws : List scalar)
      (w : scalar) (Φ : val → IProp GF),
      ⌜ws[sint.nat i]? = some w ∧ CanonicalScalar w ∧
        (∀ pair ∈ xs, pair.First'.arr.length = 66 ∧ pair.Second'.arr.length = 66)⌝ -∗
      ownBool used (DFrac.own 1) false -∗
      g.keys' ↦*{dq} roster -∗ g.weights' ↦*{dq} ws -∗ g.message' ↦* m -∗
      ns ↦* xs -∗ msg ↦* supplied -∗
      ▷ (∀ (z : GoArray w8 66) (ok : Bool),
        ownBool used (DFrac.own 1) true -∗ ns ↦* xs -∗ msg ↦* supplied -∗
        ⌜FinishResult sp g i early m supplied key own xs w d k1 k2 z ok⌝ -∗
        Φ (PairV #z #ok)) -∗
        WP (App (App (Val #f) (Val #ns)) (Val #msg)) {{ Φ }})

-- Both Start and Claim install this closure. The captured scalars stay
-- available for the first call after Claim clears the reservation.
theorem wp_sign_once (g : SigningGroup) (i : w64) (d k1 k2 : scalar)
    (own : PublicNonce) (early : Bool) (roster : List (GoArray w8 66)) (dq : DFrac)
    (m : List w8) (pk : GoArray w8 66) (width : pk.arr.length = 66)
    (lo : 0 ≤ sint.Z i) (hi : sint.Z i < sint.Z g.keys'.len) (slot : roster[(sint.Z i).toNat]? = some pk)
    (cd : CanonicalScalar d) (c1 : CanonicalScalar k1) (c2 : CanonicalScalar k2)
    (sp : Spec.Profile) (hid : transcriptBytes g.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable PublicNonce.ty PublicNonce]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ curveReady (GF := GF) ∗ isPkgInit pkg_id.sync.atomic }}
      (App (App (App (App (App (App (Val (g @!! SigningGroup.ty @!! go!"signOnce"))
        (Val #i)) (Val #d)) (Val #k1)) (Val #k2)) (Val #own)) (Val #early))
    {{ (finish : GoFunc), RET #finish; ⌜finish ≠ func.nil⌝ ∗
      NonceCalls finish sp g i early m pk own roster dq (decodeWords d)
        (decodeWords k1) (decodeWords k2) }} := by
  obtain ⟨a,b⟩ := own
  wp_start as ⟨#ready,#atomic⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  iapply HΦ
  isplitr
  · ipureintro; intro h; cases h

  -- Both the first call and every later call exchange the same flag.
  iunfold NonceCalls
  iexists used_ptr
  isplitl [used]
  · simp only [ownBool_unseal,ownBoolDef,b32w, Bool.false_eq_true,ite_false]
    rw [show ({ «_#0'» := zero_val _, v' := W32 0 } : Bool') = zero_val Bool' by rfl]
    iexact used
  isplitr
  · iunfold ReuseRejected
    imodintro
    iintro %ns %buf %post flag finish
    wp_auto
    wp_apply wp_nonce_swap_owned used_ptr true $$ [$flag] as flag
    iapply finish
    iframe
  iintro %ns %buf %pairs %supplied %ws %w %post %assumptions flag roster coeffs original rosterData src finish
  wp_auto
  wp_apply wp_nonce_swap_owned used_ptr false $$ [$flag] as flag
  ihave %sizes := ownSlice_len _ _ _ $$ rosterData
  wp_if_destruct
  rotate_left
  · ispecialize finish $$ %(zero_val (GoArray w8 66)) %false flag rosterData src
    iapply finish
    ipureintro
    have bad : pairs.length ≠ (sint.Z g.keys'.len).toNat := by word
    simp [FinishResult,bad]
  have within : sint.nat i < pairs.length := by word
  let pair := pairs[sint.nat i]
  have here : pairs[sint.nat i]? = some pair := List.getElem?_eq_getElem within
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := PublicNonce.ty) (V := PublicNonce) pair (PublicNonce.mk a b))
  rw [ite_eq_left (And.intro lo (show sint.Z i < sint.Z ns.len by word))]
  wp_apply wp_load_slice_index ns _ pairs (DFrac.own 1) pair lo $$ [rosterData] as rosterData
  · iframe; ipureintro; exact here
  have plen : pairs.length = (sint.Z g.keys'.len).toNat := by word
  wp_if_destruct
  rotate_left
  · ispecialize finish $$ %(zero_val (GoArray w8 66)) %false flag rosterData src
    iapply finish
    ipureintro
    have mismatch : pair ≠ PublicNonce.mk a b :=
      fun e => Hif (congrArg PublicNonce.First' e)
    simp [FinishResult,here,mismatch]
  wp_if_destruct
  rotate_left
  · ispecialize finish $$ %(zero_val (GoArray w8 66)) %false flag rosterData src
    iapply finish
    ipureintro
    have mismatch : pair ≠ PublicNonce.mk pair.First' b :=
      fun e => Hif (congrArg PublicNonce.Second' e)
    simp [FinishResult,here,mismatch]

  cases early <;> wp_auto <;> first
  | wp_method_call
    wp_auto
    wp_apply wp_bind_message g buf supplied (DFrac.own 1) $$ [$src] as %boundMsg ⟨src,data,-⟩
    let boundG := {g with message' := boundMsg}
    wp_method_call
    wp_auto
    wp_apply wp_session boundG ns pairs supplied (DFrac.own 1) assumptions.2.2 sp hid
      primitive expand32 convert32 convert66 $$ [$rosterData $data] as %t %valid ⟨rosterData,-,%session⟩
  | wp_apply wp_bytes_to_string buf supplied (DFrac.own 1) $$ src as src
    iStructNamed g
    wp_apply wp_bytes_to_string g.message' m (DFrac.own 1) $$ original as original
    wp_if_destruct
    rotate_left
    · ispecialize finish $$ %(zero_val (GoArray w8 66)) %false flag rosterData src
      iapply finish
      ipureintro
      simp [FinishResult,Hif]
    subst supplied
    let boundG := g
    wp_method_call
    wp_auto
    wp_apply wp_session g ns pairs m (DFrac.own 1) assumptions.2.2 sp hid
      primitive expand32 convert32 convert66 $$ [$rosterData $original] as %t %valid ⟨rosterData,-,%session⟩

  all_goals
    -- Both branches now have a signing round for the supplied bytes.
    have lenEq : ns.len = g.keys'.len := by assumption
    change RoundResult sp g _ (if ns.len = g.keys'.len then sumNonces pairs else none) t valid at session
    rw [ite_eq_left lenEq] at session
    cases valid
    · wp_auto
      ispecialize finish $$ %(zero_val (GoArray w8 66)) %false flag rosterData src
      iapply finish
      ipureintro
      simp [FinishResult,plen,here]
      exact ⟨t,Or.inl session⟩
    obtain ⟨bindOk,challengeOk,_⟩ := round_canonical session
    wp_auto
    ihave %wdims := ownSlice_len _ _ _ $$ coeffs
    obtain ⟨wbound,_⟩ := List.getElem?_eq_some_iff.mp assumptions.1
    have whi : sint.Z i < sint.Z g.weights'.len := by word
    rw [ite_eq_left (And.intro lo whi)]
    wp_apply wp_load_slice_index g.weights' _ ws dq w lo $$ [coeffs] as coeffs
    · iframe; ipureintro; exact assumptions.1
    wp_apply wp_partial _ _ _ w t c1 c2 cd assumptions.2.1 bindOk challengeOk as %z %hz
    wp_method_call
    wp_auto
    have pw := assumptions.2.2 pair (List.getElem_mem within)
    wp_apply wp_check_entry boundG i z t pk pair w width pw roster ws dq lo slot
      assumptions.1 hz.1 assumptions.2.1 bindOk challengeOk convert66
      $$ [$ready roster coeffs] as ⟨-,-⟩
    · iframe

    -- The share is released only after its own equation passes.
    cases accepted : partialEquation (readPoint pk) (readPoint pair.First') (readPoint pair.Second')
        (decodeWords z) (decodeWords t.b') (decodeWords t.e') (decodeWords w)
    · wp_auto
      ispecialize finish $$ %(zero_val (GoArray w8 66)) %false flag rosterData src
      iapply finish
      ipureintro
      rw [hz.2] at accepted
      simp [FinishResult,plen,here]
      refine ⟨t,Or.inr ⟨session,?_⟩⟩
      exact accepted
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_scalar_bytes z.arr hz.1.1
    ispecialize finish $$ %(array.mk 66 (bigBytes z.arr)) %true flag rosterData src
    iapply finish
    ipureintro
    have enc := bigBytes_eq z.arr hz.1.1
    change transcriptBytes (bigBytes z.arr) = be 66 (decodeWords z) at enc
    rw [hz.2] at accepted enc
    simp [FinishResult,plen,here]
    exact ⟨t,session,accepted,enc⟩

-- Once the secret matches the selected slot, Start must derive both
-- public nonce points or return the empty result. On success the
-- callback captures the same scalars that produced those points.
theorem wp_start_nonces (g : SigningGroup) (i : w64) (bs : List w8)
    (fresh : GoArray w8 32) (early : Bool) (len : bs.length = 66)
    (roster : List (GoArray w8 66)) (dq : DFrac) (m : List w8)
    (small : wideValue bs < n) (nz : wideValue bs ≠ 0) (lo : 0 ≤ sint.Z i)
    (key : GoArray w8 66) (slot : roster[(sint.Z i).toNat]? = some key)
    (matchKey : Packed (Triple.accumulate (wideValue bs) 105) key true)
    (sp : Spec.Profile) (hid : transcriptBytes g.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) g.suite'.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable PublicNonce.ty PublicNonce]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]
    [go.IsStrictlyComparable scalar.ty scalar] :
    {{ curveReady (GF := GF) ∗ isPkgInit pkg_id.sync.atomic ∗ g.keys' ↦*{dq} roster ∗ g.message' ↦* m }}
      (App (App (App (App (Val (g @!! SigningGroup.ty @!! go!"Start")) (Val #i))
        (Val #(array.mk 66 bs))) (Val #fresh)) (Val #early))
    {{ (out : PublicNonce) (finish : GoFunc) (ok : Bool), RET (PairV (PairV #out #finish) #ok);
      g.keys' ↦*{dq} roster ∗ g.message' ↦* m ∗
      (let fields := [fresh.arr,bs,key.arr,g.list'.arr,g.pk'.arr]
        let k := fun j => if early then Spec.hash sp ("musig/pre/nonce" ++ j) (fields.map transcriptBytes)
          else Spec.hash sp ("musig/nonce" ++ j) ((fields ++ [m]).map transcriptBytes)
        iprop(⌜NonceOutput (k "1") (k "2") out finish ok⌝ ∗ if ok then
          NonceCalls finish sp g i early m key out roster dq (wideValue bs) (k "1") (k "2") else True)) }} := by
  wp_start as ⟨#ready,#atomic,items,msg⟩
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
  ihave %gn := typedPointsto_not_null _ _ _ $$ g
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
  wp_apply wp_packed q _ hq convert66 as %pk %valid %packed
  rw [value] at packed
  -- The packed key includes the parity bit.
  have same : valid = true ∧ pk = key := by
    unfold Packed at *
    split at matchKey
    · simp at matchKey
    rename_i finite
    rw [ite_eq_right finite] at packed
    refine ⟨packed.1,?_⟩
    have bytes := congrArg (fun a : Array UInt8 => a.toList.map UInt8.toBitVec)
      (packed.2.trans matchKey.2.symm)
    simp [Function.comp_def] at bytes
    cases pk; cases key; congr
  obtain ⟨rfl,rfl⟩ := same
  wp_auto
  rw [ite_eq_left (And.intro lo hi)]
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 66 go.byte) (V := GoArray w8 66) pk pk)
  wp_apply wp_load_slice_index g.keys' _ roster dq pk lo $$ [items] as items
  · iframe
    ipureintro
    exact slot
  simp only [show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0,
    show W64 32 - W64 0 = W64 32 by rfl, show W64 66 - W64 0 = W64 66 by rfl, show W64 64 - W64 0 = W64 64 by rfl]
  let fs := slice.mk fresh_ptr (W64 32) (W64 32)
  let ds' := slice.mk secret_ptr (W64 66) (W64 66)
  let ks := slice.mk pk_ptr (W64 66) (W64 66)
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
  ihave kb := slice_array pk_ptr 66 pk (by omega) $$ pk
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
      (DFrac.own 1) (DFrac.own 1) rfl hid (by decide) primitive convert66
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
      (DFrac.own 1) (DFrac.own 1) rfl hid (by decide) primitive convert66
      $$ [$headers inputs] as %k2 ⟨-,inputs,%h2⟩
    · simp only [List.zip_cons_cons,List.zip_nil_left] at *
      iexact inputs
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨lb,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨pb,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨msg,-⟩
  case' true =>
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_hashScalar g.suite' sp (go!"musig/pre/nonce" ++ go!"1") "musig/pre/nonce1"
      _ [fs,ds',ks,ls,ps] [fresh.arr,bs,pk.arr,g.list'.arr,g.pk'.arr]
      (DFrac.own 1) (DFrac.own 1) rfl hid (by decide) primitive convert66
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
      (DFrac.own 1) (DFrac.own 1) rfl hid (by decide) primitive convert66
      $$ [$headers inputs] as %k2 ⟨-,inputs,%h2⟩
    · simp only [List.zip_cons_cons,List.zip_nil_left] at *
      iexact inputs
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨lb,inputs⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨pb,inputs⟩

  -- After expansion the two branches execute the same curve operations.
  all_goals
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
    first
    | iapply HΦ
      iframe
      (isplitr; · ipureintro; exact nonce_failed ha hb rfl)
      simp only [Bool.false_eq_true,ite_false]
      itrivial
    | wp_method_call
      -- Recover the two arrays borrowed by the transcript. The
      -- closure copies the entire group before binding the message.
      ihave list : (g_ptr.[SigningGroup, go!"list"] ↦ g.list' : IProp GF) $$ [lb]
      · simp only [ownSlice_unseal,ownSliceDef] at *
        icases lb with (%bad | ⟨data,-⟩)
        · have h := congrArg (fun x : GoSlice => x.len) bad.1
          exact False.elim ((by decide : W64 64 ≠ W64 0) h)
        rw [show sint.Z ls.len = 64 by rfl,show ls.ptr = g_ptr.[SigningGroup, go!"list"] by rfl]
        iexact data
      ihave aggregate : (g_ptr.[SigningGroup, go!"pk"] ↦ g.pk' : IProp GF) $$ [pb]
      · simp only [ownSlice_unseal,ownSliceDef] at *
        icases pb with (%bad | ⟨data,-⟩)
        · have h := congrArg (fun x : GoSlice => x.len) bad.1
          exact False.elim ((by decide : W64 66 ≠ W64 0) h)
        rw [show sint.Z ps.len = 66 by rfl,show ps.ptr = g_ptr.[SigningGroup, go!"pk"] by rfl]
        iexact data
      ihave group : (g_ptr ↦ g : IProp GF) $$ [suite keys weights list aggregate message tweak]
      · iapply typedPointsto_combine _ _ _ gn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      wp_auto
      have c1 : CanonicalScalar (array.mk 9 xs) := by
        refine ⟨h1.1,?_⟩
        rw [h1.2]
        exact Nat.mod_lt _ (by decide)
      have c2 : CanonicalScalar (array.mk 9 ys) := by
        refine ⟨h2.1,?_⟩
        rw [h2.2]
        exact Nat.mod_lt _ (by decide)
      have cd : CanonicalScalar (array.mk 9 ds) := ⟨size,by rw [value]; exact small⟩
      wp_apply wp_sign_once g i _ _ _ ⟨a,b⟩ _ roster dq m pk (by omega)
        lo hi slot cd c1 c2 sp hid primitive expand32 convert32 convert66 $$ [$ready $atomic] as %f ⟨%live,calls⟩
      iapply HΦ
      iframe
      isplitr
      · ipureintro; exact nonce_live ha hb live
      simp only [ite_true,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,
        show "musig/pre/nonce" ++ "1" = "musig/pre/nonce1" by rfl,
        show "musig/pre/nonce" ++ "2" = "musig/pre/nonce2" by rfl,
        show "musig/nonce" ++ "1" = "musig/nonce1" by rfl,
        show "musig/nonce" ++ "2" = "musig/nonce2" by rfl]
      rw [← value,← h1.2,← h2.2]
      iexact calls

omit [go.IsStrictlyComparable field.ty field] [DecidableEq PublicNonce] in
open sync.atomic in
-- An alias cannot acquire a second signing closure after a successful
-- exchange of the flag, even if the first context failed validation.
theorem wp_claim_spent (l : Loc) (g : SigningGroup) (i : w64)
    (secret : GoArray w8 66) (early : Bool) (present : l ≠ Loc.null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
       isPkgInit pkg_id.sync.atomic ∗ ownBool l.[Reservation, go!"used"] (DFrac.own 1) true }}
      (App (App (App (App (Val (l @!! go.GoType.PointerType Reservation.ty @!! go!"Claim"))
        (Val #g)) (Val #i)) (Val #secret)) (Val #early))
    {{ RET (PairV (PairV #(zero_val PublicNonce) #func.nil) #false);
       ownBool l.[Reservation, go!"used"] (DFrac.own 1) true }} := by
  wp_start as flag
  wp_auto
  wp_if_destruct
  · contradiction
  wp_apply wp_nonce_swap_owned _ true $$ [$flag] as flag
  wp_end

end
end Perennial
