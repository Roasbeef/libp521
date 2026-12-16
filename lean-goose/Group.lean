import SigningRound
import MultiScalar

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2048

abbrev RosterKey := GoArray w8 66

def rosterBytes (ks : List RosterKey) := ks.flatMap fun k => k.arr

def rosterHash (sp : Spec.Profile) (ks : List RosterKey) :=
  Spec.derive sp 64 "musig/list" [transcriptBytes (rosterBytes ks)]

-- Signer indices start at zero, so the second distinct signer gets one.
def keyWeight (sp : Spec.Profile) (digest : Bytes) (i : Nat) (k : RosterKey) :=
  if i = 1 then 1 else Spec.hash sp "musig/weight" [digest,transcriptBytes k.arr]

def distinctKeys (ks : List RosterKey) (count : Nat) :=
  ∀ i, i < count → ∀ j, j < i → ks[j]? ≠ ks[i]?

variable [GooseExts]

def rosterSum (sp : Spec.Profile) (digest : Bytes) (ks : List RosterKey) : Nat → Option Triple
  | 0 => some ⟨0,1,0⟩
  | i+1 => do
    let q ← rosterSum sp digest ks i
    let k ← ks[i]?
    let pt ← readPoint k
    let a := keyWeight sp digest i k
    if a = 0 then none else some (q.sum (pt.scanDigits a 130))

omit [GooseExts] in
private theorem sum_failure (sp : Spec.Profile) (digest : Bytes) (ks : List RosterKey)
    (i j : Nat) (le : i ≤ j) (h : rosterSum sp digest ks i = none) :
    rosterSum sp digest ks j = none := by
  induction le with
  | refl => exact h
  | step _ ih => simp [rosterSum,ih]

def weightsMatch (sp : Spec.Profile) (digest : Bytes) (ks : List RosterKey)
    (ws : List scalar) (limit : Nat) :=
  ∀ i, i < limit → ∀ k, ks[i]? = some k →
    ∃ w, ws[i]? = some w ∧ CanonicalScalar w ∧
      decodeWords w = keyWeight sp digest i k

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) RosterKey]

open Classical in
def groupResult (pr : github_com.roasbeef.libp521.internal.curve.Profile) (sp : Spec.Profile) (ks : List RosterKey) (msg : List w8)
    (g : SigningGroup) (ok : Bool) : IProp GF :=
  let digest := rosterHash sp ks
  let fail := iprop(⌜ok = false ∧ g = zero_val SigningGroup⌝ : IProp GF)
  if ks.length < 2 ∨ ¬distinctKeys ks ks.length then fail else
  match rosterSum sp digest ks ks.length with
  | none => fail
  | some q =>
    if q.z = 0 then fail else
    iprop(∃ ws : List scalar, g.keys' ↦* ks ∗ g.weights' ↦* ws ∗ g.message' ↦* msg ∗
      ⌜ok = true ∧ g.tweak' = zero_val scalar ∧ g.suite' = pr ∧ transcriptBytes g.list'.arr = digest ∧
        transcriptBytes g.pk'.arr = pack ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩ ∧
        ws.length = ks.length ∧ weightsMatch sp digest ks ws ks.length⌝)

theorem wp_group (pr : github_com.roasbeef.libp521.internal.curve.Profile) (sp : Spec.Profile) (keys message : GoSlice)
    (ks : List RosterKey) (msg : List w8) (width : ∀ k ∈ ks, k.arr.length = 66)
    (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (expand64 : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 64))
    (expand66 : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 66))
    (convert64 : SliceArraySpec (GF := GF) 64)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      keys ↦* ks ∗ message ↦* msg }}
      (App (App (Val (pr @!! Profile.ty @!! go!"Group")) (Val #keys)) (Val #message))
    {{ (g : SigningGroup) (ok : Bool), RET (PairV #g #ok);
      keys ↦* ks ∗ message ↦* msg ∗ groupResult pr sp ks msg g ok }} := by
  wp_start as ⟨input,body⟩
  ihave %dims := ownSlice_len _ _ _ $$ input
  wp_auto
  wp_if_destruct
  · have short : ks.length < 2 := by word
    iapply HΦ
    iframe
    iunfold groupResult
    simp only [ite_eq_left (Or.inl short)]
    ipureintro; simp
  have enough : 2 ≤ ks.length := by word
  rename_i slot
  irename : (slot ↦ zero_val w64 : IProp GF) => cursor
  -- Each accepted key extends the transcript by exactly 66 bytes.
  -- The inner loop checks it against the entire earlier prefix.
  ihave HI : iprop(∃ (i idx : w64) (sl : GoSlice),
    "i" ∷ i_ptr ↦ i ∗ "cursor" ∷ slot ↦ idx ∗ "roster" ∷ roster_ptr ↦ sl ∗
    "raw" ∷ sl ↦* rosterBytes (ks.take (sint.nat i)) ∗ "cap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
    "%bounds" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ (ks.length : Int)⌝ ∗
    "%unique" ∷ ⌜distinctKeys ks (sint.nat i)⌝) $$ [i cursor roster]
  · iexists (W64 0),_,slice.nil
    ihave raw : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    ihave cap : (ownSliceCap w8 slice.nil (DFrac.own 1) : IProp GF) $$ []
    · iapply ownSliceCap_nil
    rw [show rosterBytes (ks.take (sint.nat (W64 0))) = [] by rfl]
    iframe
    ipureintro
    exact ⟨by word,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  wp_for HI
  wp_if_destruct
  · have less : sint.Z i < sint.Z keys.len := by simpa using Hif
    have within : sint.nat i < ks.length := by word
    let k := ks[sint.nat i]
    have hk : ks[sint.nat i]? = some k := List.getElem?_eq_getElem within
    simp only [ite_eq_left (And.intro bounds.1 less)]
    wp_apply wp_load_slice_index keys _ ks (DFrac.own 1) k bounds.1 $$ [input] as input
    · iframe; ipureintro; exact hk
    ihave HJ : iprop(∃ j : w64, "j" ∷ j_ptr ↦ j ∗
        "%range" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z i⌝ ∗
        "%fresh" ∷ ⌜∀ a, a < sint.nat j → ks[a]? ≠ some k⌝) $$ [j]
    · iexists (W64 0)
      iframe
      ipureintro
      exact ⟨by word,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
    wp_for HJ
    wp_if_destruct
    · have lt : sint.Z j < sint.Z i := by simpa using Hif
      have earlier : sint.nat j < ks.length := by word
      let other := ks[sint.nat j]
      have ho : ks[sint.nat j]? = some other := List.getElem?_eq_getElem earlier
      rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z keys.len by word)]
      wp_apply wp_load_slice_index keys _ ks (DFrac.own 1) other range.1 $$ [input] as input
      · iframe; ipureintro; exact ho
      by_cases dup : other = k
      · rw [decide_eq_true dup]
        wp_auto
        wp_for_post
        wp_for_post
        iapply HΦ
        iframe
        have bad : ¬distinctKeys ks ks.length := by
          intro all
          exact all _ within (sint.nat j) (by word) (ho.trans ((congrArg some dup).trans hk.symm))
        iunfold groupResult
        simp only [ite_eq_left (Or.inr bad)]
        ipureintro; simp
      rw [decide_eq_false dup]
      wp_auto
      wp_for_post
      iframe
      iexists (j + W64 1)
      iframe
      ipureintro
      refine ⟨by word,?_⟩
      intro a before
      by_cases atJ : a = sint.nat j
      · simpa [atJ,ho] using dup
      exact fresh a (by word)
    have stop : ¬sint.Z j < sint.Z i := by simpa using Hif
    rw [show sint.nat j = sint.nat i by word] at fresh
    rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 66 - W64 0 = W64 66 by rfl]
    have len := width k (List.getElem_mem within)
    ihave bytes := slice_array key_ptr 66 k (by omega) $$ key
    wp_apply wp_slice_append (st := go.SliceType go.byte) sl _ _ k.arr (DFrac.own 1)
      $$ [$raw $cap $bytes] as %out ⟨raw,cap,-⟩
    wp_for_post
    iframe
    iexists (i + W64 1),i,out
    have step : rosterBytes (ks.take (sint.nat (i+W64 1))) =
        rosterBytes (ks.take (sint.nat i)) ++ k.arr := by
      rw [show sint.nat (i+W64 1) = sint.nat i + 1 by word,List.take_add_one,hk]
      simp [rosterBytes]
    rw [step]
    iframe
    ipureintro
    refine ⟨by word,?_⟩
    intro a ha b hb
    by_cases last : a = sint.nat i
    · rw [last,hk]
      exact fresh b (by omega)
    exact unique a (by word) b hb
  have stop : ¬sint.Z i < sint.Z keys.len := by simpa using Hif
  have done : sint.nat i = ks.length := by word
  rw [done] at unique
  rw [done,List.take_length]
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [sl]
  isplitr
  · ipureintro; rfl
  iintro %hdr ⟨headers,-⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_expand pr sp (W64 64) (go!"musig/list") "musig/list" _ [sl]
    [rosterBytes ks] (DFrac.own 1) (DFrac.own 1) rfl (by decide) hid (by decide)
    expand64 $$ [headers raw] as %buf ⟨-,-,%bs,hash,-,%digest⟩
  · iframe
    simp only [List.zip_cons_cons,List.zip_nil_left]
    iframe
    iapply BigSepL.bigSepL_nil.2
    iempintro
  have bl : bs.length = 64 := digest.1
  have heq : transcriptBytes bs = rosterHash sp ks := digest.2
  wp_apply convert64 _ _ (DFrac.own 1) bl $$ hash as hash
  wp_apply wp_slice_make2 (V := scalar) keys.len $$ [] as %weights ⟨values,-⟩
  · ipureintro; exact dims.2
  wp_apply wp_infinity
  rw [← identityPoint.eq_def]
  ihave %wd := ownSlice_len _ _ _ $$ values
  simp only [List.length_replicate] at wd
  have size : weights.len = keys.len := by word
  have accept : ¬(ks.length < 2 ∨ ¬distinctKeys ks ks.length) :=
    not_or.mpr ⟨Nat.not_lt.mpr enough,fun h => h unique⟩
  let digestBytes := rosterHash sp ks
  rename_i slot2
  irename : (slot2 ↦ zero_val w64 : IProp GF) => cursor2
  -- The list hash is fixed before any coefficient is computed.
  -- The sum and weights describe the same signer prefix.
  ihave HW : iprop(∃ (j idx : w64) (ws : List scalar) (q : point) (v : Triple),
    "i" ∷ i_ptr ↦ j ∗ "cursor2" ∷ slot2 ↦ idx ∗ "values" ∷ weights ↦* ws ∗
    "sum" ∷ sum_ptr ↦ q ∗
    "%range" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (ks.length : Int)⌝ ∗
    "%len" ∷ ⌜ws.length = ks.length⌝ ∗
    "%matchW" ∷ ⌜weightsMatch sp digestBytes ks ws (sint.nat j)⌝ ∗
    "%partialSum" ∷ ⌜rosterSum sp digestBytes ks (sint.nat j) = some v⌝ ∗
    "%pt" ∷ ⌜PointEncodes q v⌝) $$ [i cursor2 values sum]
  · iexists (W64 0),_,(List.replicate (sint.nat keys.len) (zero_val scalar)),identityPoint,
      (⟨0,1,0⟩ : Triple)
    iframe
    ipureintro
    exact ⟨by word,by rw [List.length_replicate]; word,fun _ lt => False.elim (Nat.not_lt_zero _ lt),
      rfl,⟨⟨rfl,by exact (by decide : 0 < p),rfl⟩,⟨rfl,by exact (by decide : 1 < p),rfl⟩,
        ⟨rfl,by exact (by decide : 0 < p),rfl⟩⟩⟩
  wp_for HW
  wp_if_destruct
  · have less : sint.Z j < sint.Z keys.len := by simpa using Hif
    have within : sint.nat j < ks.length := by word
    let k := ks[sint.nat j]
    have hk : ks[sint.nat j]? = some k := List.getElem?_eq_getElem within
    have kl := width k (List.getElem_mem within)
    simp only [ite_eq_left (And.intro range.1 less)]
    wp_apply wp_load_slice_index keys _ ks (DFrac.own 1) k range.1 $$ [input] as input
    · iframe; ipureintro; exact hk
    wp_apply wp_readPoint k kl convert66 as %P %ok %parsed
    cases read : readPoint k
    · rw [read] at parsed
      have bad : ok = false := parsed
      subst ok
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      have fail : rosterSum sp digestBytes ks (sint.nat j+1) = none := by
        simp [rosterSum,partialSum,hk,read]
      iunfold groupResult
      unfold digestBytes at fail
      rw [ite_eq_right accept,sum_failure _ _ _ _ _ within fail]
      ipureintro; exact ⟨rfl,rfl⟩
    rename_i Q
    rw [read] at parsed
    obtain ⟨rfl,hP⟩ := parsed
    wp_auto
    let coeff := keyWeight sp digestBytes (sint.nat j) k
    have bound : coeff < n := by
      unfold coeff keyWeight
      split
      · decide
      exact Nat.mod_lt _ (by decide)
    wp_if_join (fun ret => (iprop(⌜ret = executeVal⌝ ∗ s_ptr ↦ pr ∗ l_ptr ↦ array.mk 64 bs ∗
      ∃ a : scalar, a_ptr ↦ a ∗ ⌜a.arr.length = 9 ∧ decodeWords a = coeff⌝) : IProp GF))
      with [s l key a]
    · have one : sint.nat (W64 1) = 1 := by rfl
      iframe
      ipureintro
      simp only [coeff,keyWeight,one,ite_true]
      exact ⟨rfl,rfl⟩
    · have other : sint.nat j ≠ 1 := by word
      simp only [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,
        show W64 64 - W64 0 = W64 64 by rfl,show W64 66 - W64 0 = W64 66 by rfl]
      let ls := slice.mk l_ptr (W64 64) (W64 64)
      let ks' := slice.mk key_ptr (W64 66) (W64 66)
      ihave lb := slice_array l_ptr 64 (array.mk 64 bs) (by simp [bl]) $$ l
      ihave kb := slice_array key_ptr 66 k (by omega) $$ key
      wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [ls,ks']
      isplitr
      · ipureintro; rfl
      iintro %ptr ⟨hdrs,-⟩
      wp_auto
      wp_method_call
      wp_auto
      wp_apply wp_hashScalar pr sp (go!"musig/weight") "musig/weight" _
        [ls,ks'] [bs,k.arr] (DFrac.own 1) (DFrac.own 1) rfl hid (by decide)
        expand66 convert66 $$ [hdrs lb kb] as %h ⟨-,inputs,%hv⟩
      · iframe
        simp only [List.zip_cons_cons,List.zip_nil_left]
        iframe
        iapply BigSepL.bigSepL_nil.2
        iempintro
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨code,-⟩
      rw [ownSlice_unseal]
      iunfold ownSliceDef at code
      icases code with (nil | ⟨l,_⟩)
      · icases nil with %bad
        have clash := congrArg (fun s : GoSlice => s.len) bad.1
        exact False.elim ((by decide : W64 64 ≠ W64 0) clash)
      iframe
      ipureintro
      simpa only [coeff,keyWeight,ite_eq_right other,List.map_cons,List.map_nil,heq] using And.intro True.intro hv
    iintro %ret ⟨%he,s,l,%a,a,%ha⟩
    subst ret
    haveI cmp := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
      (t := scalar.ty) (V := scalar) a (zero_val scalar))
    have enc : Encodes a coeff :=
      ⟨ha.1,by change decodeWords a < p; rw [ha.2]; exact Nat.lt_trans bound (by decide),ha.2⟩
    have zero : Encodes (zero_val scalar) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
    wp_auto
    wp_if_destruct
    · have missing := (enc.equal zero).mp rfl
      wp_for_post
      iapply HΦ
      iframe
      have fail : rosterSum sp digestBytes ks (sint.nat j+1) = none := by
        unfold coeff at missing
        simp [rosterSum,partialSum,hk,read,missing]
      iunfold groupResult
      unfold digestBytes at fail
      rw [ite_eq_right accept,sum_failure _ _ _ _ _ within fail]
      ipureintro; exact ⟨rfl,rfl⟩
    have nz := mt (enc.equal zero).mpr Hif
    clear cmp
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z weights.len by word)]
    wp_apply wp_store_slice_index weights _ ws a $$ [values] as values
    · iframe; ipureintro; word
    wp_method_call
    wp_auto
    wp_apply wp_point_mul P Q a.arr hP ha.1
      (by change decodeWords a < _; rw [ha.2]; exact Nat.lt_trans bound (by decide)) as %mul %hm
    wp_method_call
    wp_auto
    wp_apply wp_point_add _ _ _ _ pt hm as %next %hn
    wp_for_post
    iframe
    iexists (j + W64 1),j,(ws.set (sint.nat j) a),next,(v.sum (Q.scanDigits coeff 130))
    iframe
    ipureintro
    rw [show sint.nat (j+W64 1) = sint.nat j + 1 by word]
    refine ⟨by word,by simpa,?_,?_,?_⟩
    · intro u lt key hu
      by_cases eq : sint.nat j = u
      · subst u
        rw [hk] at hu
        obtain rfl := Option.some.inj hu
        exact ⟨a,by simp [len,within],⟨ha.1,by rw [ha.2]; exact bound⟩,ha.2⟩
      obtain ⟨c,hc,cw,cv⟩ := matchW u (by omega) key hu
      exact ⟨c,by simp [eq,hc],cw,cv⟩
    · unfold coeff at nz
      simp [rosterSum,partialSum,hk,read,nz,coeff]
    · change PointEncodes next (v.sum (Q.scanDigits (decodeWords a) 130)) at hn
      rwa [ha.2] at hn
  have stop2 : ¬sint.Z j < sint.Z keys.len := by simpa using Hif
  have done2 : sint.nat j = ks.length := by word
  rw [done2] at partialSum matchW
  wp_method_call
  wp_auto
  wp_apply wp_packed q v pt convert66 as %pk %finite %packed
  unfold Packed at packed
  by_cases inf : v.z = 0
  · rw [ite_eq_left inf] at packed
    have fail := packed.1
    subst finite
    wp_auto
    iapply HΦ
    iframe
    iunfold groupResult
    unfold digestBytes at partialSum
    simp only [ite_eq_right accept,partialSum,ite_eq_left inf]
    ipureintro; simp
  rw [ite_eq_right inf] at packed
  obtain ⟨rfl,enc⟩ := packed
  wp_auto
  wp_apply wp_slice_append (st := go.SliceType (go.ArrayType 66 go.byte)) slice.nil [] keys ks
    (DFrac.own 1) $$ [input] as %copyK ⟨roster,_,input⟩
  · iframe
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_apply wp_slice_append (st := go.SliceType go.byte) slice.nil [] message msg (DFrac.own 1)
    $$ [body] as %copyM ⟨text,_,body⟩
  · iframe
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  rw [show ((64 : Nat) : Int) = 64 by rfl]
  wp_auto
  iapply HΦ
  iframe
  iunfold groupResult
  unfold digestBytes at partialSum
  simp only [ite_eq_right accept,partialSum,ite_eq_right inf,List.nil_append]
  iexists ws
  iframe
  ipureintro
  exact ⟨trivial,trivial,trivial,heq,enc,len,matchW⟩

omit [go.IsStrictlyComparable scalar.ty scalar] [go.IsStrictlyComparable (go.ArrayType 66 go.byte) RosterKey] in
-- One step must preserve the signer list and weights. Failure on a bad
-- scalar or an infinite intermediate sum cannot be hidden by a later step.
theorem wp_applyTweak (g : SigningGroup) (bs : List w8) (len : bs.length = 66)
    (kl : g.pk'.arr.length = 66) (canon : CanonicalScalar g.tweak')
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ curveReady (GF := GF) }}
      (App (Val (g @!! SigningGroup.ty @!! go!"ApplyTweak")) (Val #(array.mk 66 bs)))
    {{ (out : SigningGroup) (ok : Bool), RET (PairV #out #ok);
      let x := wideValue g.pk'.arr % 2^527
      let parity := wideValue g.pk'.arr / 2^527
      let q := (liftTriple x parity).sum (Triple.accumulate (wideValue bs) 105)
      iprop(⌜if CanLift x parity ∧ wideValue bs < n ∧ q.z ≠ 0 then
        ok = true ∧ Packed q out.pk' true ∧ CanonicalScalar out.tweak' ∧
        decodeWords out.tweak' = (decodeWords g.tweak' + wideValue bs) % n ∧
        out = {g with pk' := out.pk', tweak' := out.tweak'}
      else ok = false ∧ out = zero_val SigningGroup⌝) }} := by
  wp_start as #ready
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_parseScalar bs len as %t %valid %parsed
  ihave %nn := typedPointsto_not_null _ _ _ $$ g
  iStructNamed g
  wp_apply wp_parsePacked _ kl convert66 as %q %ok %point
  simp only [Lifted] at point
  unfold Parsed at parsed
  split at point
  · rename_i good
    obtain ⟨rfl,enc⟩ := point
    split at parsed
    · rename_i small
      obtain ⟨rfl,size,value⟩ := parsed
      obtain ⟨ts⟩ := t
      wp_auto
      wp_apply wp_mulBase_ready ts size $$ ready as %u %hu
      wp_method_call
      wp_auto
      wp_apply wp_point_add q u _ _ enc hu as %sum %hs
      wp_apply wp_packed sum _ hs convert66 as %key %finite %packed
      rw [value] at packed
      let pt := (liftTriple (wideValue g.pk'.arr % 2^527) (wideValue g.pk'.arr / 2^527)).sum
        (Triple.accumulate (wideValue bs) 105)
      change Packed pt key finite at packed
      unfold Packed at packed
      by_cases inf : pt.z = 0
      · rw [ite_eq_left inf] at packed
        obtain ⟨rfl,_⟩ := packed
        wp_auto
        iapply HΦ
        ipureintro
        rw [ite_eq_right (fun h => h.2.2 inf)]
        exact ⟨rfl,rfl⟩
      have alive := inf
      rw [ite_eq_right alive] at packed
      obtain ⟨rfl,wire⟩ := packed
      wp_auto
      wp_method_call
      wp_auto
      change Limbs.valOf ts = wideValue bs at value
      have bound : Limbs.valOf g.tweak'.arr < n := canon.2
      wp_apply wp_scalar_add g.tweak'.arr ts canon.1 size (by omega) as %hz
      ihave updated : (g_ptr ↦ {g with pk' := key, tweak' := array.mk 9 (Limbs.scalarAdd g.tweak'.arr ts)} : IProp GF)
          $$ [suite keys weights list pk message tweak]
      · iapply typedPointsto_combine _ _ _ nn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      wp_auto
      iapply HΦ
      ipureintro
      rw [ite_eq_left ⟨good,small,alive⟩]
      refine ⟨rfl,?_,⟨hz.1,?_⟩,?_,rfl⟩
      · change Packed pt key true
        unfold Packed
        rw [ite_eq_right alive]
        exact ⟨rfl,wire⟩
      · change Limbs.valOf (Limbs.scalarAdd g.tweak'.arr ts) < n
        rw [hz.2]
        exact Nat.mod_lt _ (by decide)
      · change Limbs.valOf (Limbs.scalarAdd g.tweak'.arr ts) = _
        rw [hz.2,value]
        rfl
    · rename_i large
      obtain ⟨rfl,_⟩ := parsed
      wp_auto
      iapply HΦ
      ipureintro
      rw [ite_eq_right (fun h => large h.2.1)]
      exact ⟨rfl,rfl⟩
  · rename_i bad
    obtain ⟨rfl,_⟩ := point
    cases valid <;> wp_auto <;> iapply HΦ <;> ipureintro
    all_goals
      rw [ite_eq_right (fun h => bad h.1)]
      exact ⟨rfl,rfl⟩

end
end Perennial
