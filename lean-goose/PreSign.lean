import Sign
import PreVerify

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 8000

def preSignResult (sp : Spec.Profile) (secret msg aux adaptor : List w8)
    (out : GoArray w8 132) (ok : Bool) : Prop :=
  let x := wideValue secret
  let fail := ok = false ∧ out = zero_val (GoArray w8 132)
  let u := wideValue adaptor
  if x < n ∧ x ≠ 0 ∧ CanLift (u % 2^527) (u / 2^527) then
    ∃ pk : GoArray w8 66, Triple.packedEncoding x (transcriptBytes pk.arr) ∧
      let mask := Spec.derive sp 66 "schnorr/aux" [transcriptBytes aux]
      let masked := (be 66 x).zipWith (· ^^^ ·) mask
      let k := Spec.hash sp "schnorr/adaptor/nonce"
        [masked,transcriptBytes pk.arr,transcriptBytes adaptor,transcriptBytes msg]
      if k = 0 then fail else
        let q := (Triple.accumulate k 105).sum (liftTriple (u % 2^527) (u / 2^527))
        if q.z = 0 then fail else
        ∃ r : GoArray w8 66, transcriptBytes r.arr =
            pack ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩ ∧
          let e := Spec.hash sp "schnorr/challenge"
            [transcriptBytes r.arr,transcriptBytes pk.arr,transcriptBytes msg]
          let z := response k e x
          ∃ sig : GoArray w8 132, transcriptBytes sig.arr = transcriptBytes r.arr ++ be 66 z ∧
            if preVerifyTriple sp pk.arr msg adaptor sig.arr then ok = true ∧ out = sig else fail
  else fail

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

theorem wp_preSign (pr : github_com.roasbeef.libp521.internal.curve.Profile)
    (sp : Spec.Profile) (bs aux adaptor : List w8) (len : bs.length = 66) (al : aux.length = 32)
    (aw : adaptor.length = 66) (msg : GoSlice) (m : List w8)
    (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (expand66 : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 66))
    (expand98 : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 98))
    (convert98 : SliceArraySpec (GF := GF) 98) (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable scalar.ty scalar] :
    {{ curveReady (GF := GF) ∗ msg ↦* m }}
      (App (App (App (App (Val (pr @!! github_com.roasbeef.libp521.internal.curve.Profile.ty @!! go!"PreSign"))
        (Val #(array.mk 66 bs))) (Val #msg)) (Val #(array.mk 32 aux))) (Val #(array.mk 66 adaptor)))
    {{ (sig : GoArray w8 132) (ok : Bool), RET (PairV #sig #ok); msg ↦* m ∗
      ⌜preSignResult sp bs m aux adaptor sig ok⌝ }} := by
  wp_start as ⟨#ready,message⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_parseScalar bs len as %d %ok %parsed
  wp_apply wp_parsePacked adaptor aw convert66 as %adpt %valid %lifted
  unfold Parsed at parsed
  split at parsed
  rotate_left
  · rename_i invalid
    obtain ⟨rfl,_⟩ := parsed
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp [preSignResult,invalid]
  rename_i small
  obtain ⟨rfl,size,value⟩ := parsed
  simp only [Lifted] at lifted
  split at lifted
  case isFalse badT =>
    obtain ⟨rfl,_⟩ := lifted
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp only [preSignResult]
    rw [ite_eq_right (fun h => badT h.2.2)]
    simp
  rename_i goodT
  obtain ⟨rfl,hadpt⟩ := lifted
  change PointEncodes adpt (liftTriple (wideValue adaptor % 2^527) (wideValue adaptor / 2^527)) at hadpt
  have le : n < p := by decide
  have hd : Encodes d (wideValue bs) :=
    ⟨size,show decodeWords d < p from value.symm ▸ Nat.lt_trans small le,value⟩
  have zero : Encodes (zero_val scalar) 0 := ⟨rfl,by change 0 < p; decide,rfl⟩
  haveI dcmp := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := scalar.ty) (V := scalar) d (zero_val scalar))
  wp_auto
  wp_if_destruct
  · have eq := (hd.equal zero).mp rfl
    iapply HΦ
    iframe
    ipureintro
    simp [preSignResult,eq]
  clear dcmp
  have nz := mt (hd.equal zero).mpr Hif
  wp_apply wp_signingKey d.arr size convert66 $$ ready as %pk %pub
  have ev : Limbs.valOf d.arr = wideValue bs := value
  rw [ev] at pub
  have pl := packedWidth pub
  have canon : CanonicalScalar d := ⟨size,by change decodeWords d < n; omega⟩
  wp_method_call
  wp_auto
  wp_apply wp_scalar_bytes d.arr canon.1
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 32 - W64 0 = W64 32 by rfl]
  let seed := slice.mk aux_ptr (W64 32) (W64 32)
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [seed]
  isplitr
  · ipureintro; rfl
  iintro %loc ⟨headers,-⟩
  ihave data := slice_array aux_ptr 32 (array.mk 32 aux) (by simp [al]) $$ aux
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_expand pr sp (W64 66) (go!"schnorr/aux") "schnorr/aux" _ [seed] [aux]
    (DFrac.own 1) (DFrac.own 1) rfl (by decide) hid (by decide) expand66
    $$ [headers data] as %mask ⟨-,-,%ys,bytes,-,%expanded⟩
  · iframe
    simp only [List.zip_cons_cons,List.zip_nil_left]
    iframe
    iapply BigSepL.bigSepL_nil.2
    iempintro
  have yl : ys.length = 66 := expanded.1
  have maskedBytes : transcriptBytes ys = Spec.derive sp 66 "schnorr/aux" [transcriptBytes aux] :=
    expanded.2
  let raw := bigBytes d.arr
  have width : raw.length = 66 := by
    have h := congrArg Array.size (bigBytes_eq d.arr canon.1)
    simpa [raw,be] using h
  ihave %dims := ownSlice_len _ _ _ $$ bytes
  rename_i slot
  irename : (slot ↦ zero_val w64 : IProp GF) => cursor

  -- The first j bytes have been masked. Every later byte still
  -- belongs to the serialized secret.
  ihave HI : iprop(∃ (j idx : w64) (zs : List w8),
    "i" ∷ i_ptr ↦ j ∗ "cursor" ∷ slot ↦ idx ∗ "db" ∷ db_ptr ↦ array.mk 66 zs ∗
    "%bounds" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 66⌝ ∗
    "%zlen" ∷ ⌜zs.length = 66⌝ ∗
    "%content" ∷ ⌜∀ i : Nat, i < 66 → zs[i]? =
      if i < sint.nat j then (List.zipWith (· ^^^ ·) raw ys)[i]? else raw[i]?⌝)
    $$ [i cursor db]
  · iexists (W64 0),_,raw
    iframe
    ipureintro
    exact ⟨⟨by word,by word⟩,width,fun i _ => by rw [show sint.nat (W64 0) = 0 by rfl,ite_eq_right (Nat.not_lt_zero i)]⟩
  wp_for HI
  by_cases inRange : sint.Z j < sint.Z (W64 66)
  · rw [decide_eq_true inRange]
    rw [ite_eq_left (by decide)]
    wp_auto
    change sint.Z j < 66 at inRange
    have lt : sint.nat j < 66 := by word
    have old := content _ lt
    rw [ite_eq_right (Nat.lt_irrefl _)] at old
    let x := raw[sint.nat j]'(by omega)
    let y := ys[sint.nat j]'(by omega)
    have hx : raw[sint.nat j]? = some x := List.getElem?_eq_getElem (by omega)
    have hy : ys[sint.nat j]? = some y := List.getElem?_eq_getElem (by omega)
    icases array_acc (V := w8) db_ptr (sint.Z j) _ 66 (array.mk 66 zs) x
      (by word) (old.trans hx) $$ db with ⟨elem,back⟩
    rw [ite_eq_left (And.intro bounds.1 inRange)]
    wp_auto
    rw [ite_eq_left (And.intro bounds.1 inRange)]
    wp_auto
    have maskBound : sint.Z j < sint.Z mask.len := by word
    rw [ite_eq_left (And.intro bounds.1 maskBound)]
    wp_apply wp_load_slice_index mask _ ys (DFrac.own 1) y bounds.1 $$ [bytes] as bytes
    · iframe; ipureintro; exact hy
    ispecialize back $$ elem
    wp_for_post
    iframe
    iexists (j + W64 1),j,(zs.set (sint.nat j) (x ^^^ y))
    iframe
    ipureintro
    refine ⟨by word,by simp [zlen],?_⟩
    intro i valid
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
    by_cases same : i = sint.nat j
    · subst i
      rw [List.getElem?_set_self (by omega),ite_eq_left (Nat.lt_succ_self _)]
      simp [List.getElem?_zipWith,hx,hy]
    rw [List.getElem?_set_ne (Ne.symm same),content i valid]
    simp only [show (i < sint.nat j + 1) = (i < sint.nat j) by apply propext; omega]
  rw [decide_eq_false inRange]
  rw [ite_eq_right (by decide),ite_eq_right (by decide)]
  wp_auto
  have endIndex : sint.nat j = 66 := by word
  have zipped : zs = List.zipWith (· ^^^ ·) raw ys := by
    apply List.ext_getElem
    · simp [width,zlen,yl]
    intro i hi hj
    have h := content i (by omega)
    rw [ite_eq_left (show i < sint.nat j by omega),List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hj] at h
    exact Option.some.inj h
  have encoded : transcriptBytes raw = be 66 (decodeWords d) := bigBytes_eq _ canon.1
  let maskValue := Spec.derive sp 66 "schnorr/aux" [transcriptBytes aux]
  let masked := (be 66 (wideValue bs)).zipWith (· ^^^ ·) maskValue
  have wire : transcriptBytes zs = masked := by
    rw [zipped,xor_wire,encoded,value,maskedBytes]
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,go.arrayIndexRef_0,go.arrayIndexRef_0,
      show W64 66 - W64 0 = W64 66 by rfl]
  let ds := slice.mk db_ptr (W64 66) (W64 66)
  let ps := slice.mk pk_ptr (W64 66) (W64 66)
  let ts := slice.mk adaptor_ptr (W64 66) (W64 66)
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [ds,ps,ts,msg]
  isplitr
  · ipureintro; rfl
  iintro %parts ⟨headers,-⟩
  ihave dbs := slice_array db_ptr 66 (array.mk 66 zs) (by simp [zlen]) $$ db
  ihave pbs := slice_array pk_ptr 66 pk (by omega) $$ pk
  ihave tbs := slice_array adaptor_ptr 66 (array.mk 66 adaptor) (by simp [aw]) $$ adaptor
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_hashScalar pr sp (go!"schnorr/adaptor/nonce") "schnorr/adaptor/nonce" _ [ds,ps,ts,msg]
    [zs,pk.arr,adaptor,m] (DFrac.own 1) (DFrac.own 1) rfl hid (by decide) expand98 convert98
    $$ [headers dbs pbs tbs message] as %k ⟨-,inputs,%hk⟩
  · iframe
    simp only [List.zip_cons_cons,List.zip_nil_left]
    iframe
    iapply BigSepL.bigSepL_nil.2
    iempintro
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,tail⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ tail with ⟨pbs,others⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ others with ⟨tbs,last⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ last with ⟨message,-⟩
  ihave pk : (pk_ptr ↦ pk : IProp GF) $$ [pbs]
  · simp only [ownSlice_unseal,ownSliceDef] at *
    icases pbs with (%bad | ⟨data,-⟩)
    · have h := congrArg (fun x : GoSlice => x.len) bad.1
      exact False.elim ((by decide : W64 66 ≠ W64 0) h)
    rw [show sint.Z ps.len = 66 by rfl,show ps.ptr = pk_ptr by rfl]
    iexact data
  ihave adaptor : (adaptor_ptr ↦ array.mk 66 adaptor : IProp GF) $$ [tbs]
  · simp only [ownSlice_unseal,ownSliceDef] at *
    icases tbs with (%bad | ⟨data,-⟩)
    · have h := congrArg (fun x : GoSlice => x.len) bad.1
      exact False.elim ((by decide : W64 66 ≠ W64 0) h)
    rw [show sint.Z ts.len = 66 by rfl,show ts.ptr = adaptor_ptr by rfl]
    iexact data
  simp only [List.map_cons,List.map_nil,wire] at hk

  -- The masked bytes precede the packed public key, adaptor and message.
  let nonce := Spec.hash sp "schnorr/adaptor/nonce"
        [masked,transcriptBytes pk.arr,transcriptBytes adaptor,transcriptBytes m]
  have kn : nonce < n := Nat.mod_lt _ (by decide)
  have ke : Encodes k nonce := ⟨hk.1,by change decodeWords k < p; rw [hk.2]; exact Nat.lt_trans kn le,hk.2⟩
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := scalar.ty) (V := scalar) k (zero_val scalar))
  wp_auto
  wp_if_destruct
  · have eq := (ke.equal zero).mp rfl
    iapply HΦ
    iframe
    ipureintro
    simp only [preSignResult]
    rw [ite_eq_left ⟨small,nz,goodT⟩]
    refine ⟨pk,pub,?_⟩
    rw [ite_eq_left eq]
    simp
  have nonzero := mt (ke.equal zero).mpr Hif
  have knVal : Limbs.valOf k.arr = nonce := hk.2
  wp_apply wp_mulBase_ready k.arr hk.1 $$ ready as %kg %hkg
  wp_apply wp_point_add kg adpt _ _ hkg hadpt as %sumPoint %hsum
  let q := (Triple.accumulate nonce 105).sum
    (liftTriple (wideValue adaptor % 2^527) (wideValue adaptor / 2^527))
  change PointEncodes sumPoint ((Triple.accumulate (Limbs.valOf k.arr) 105).sum _) at hsum
  rw [knVal] at hsum
  change PointEncodes sumPoint q at hsum
  wp_apply wp_packed sumPoint q hsum convert66 as %r %finite %hr
  unfold Packed at hr
  split at hr
  · rename_i infinity
    rw [hr.1]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    simp only [preSignResult]
    rw [ite_eq_left ⟨small,nz,goodT⟩]
    refine ⟨pk,pub,?_⟩
    rw [ite_eq_right nonzero,ite_eq_left infinity]
    simp
  rename_i finiteR
  rw [hr.1]
  wp_auto
  have rl : r.arr.length = 66 := by
    have sizeR := congrArg Array.size hr.2
    simpa [pack,be] using sizeR
  have ac : CanonicalScalar k := ⟨hk.1,by change Limbs.valOf k.arr < n; rw [knVal]; exact kn⟩
  wp_method_call
  wp_auto
  wp_apply wp_challenge pr sp r.arr pk.arr rl pl msg m hid expand98 convert98
    $$ [$message] as %e ⟨message,%he⟩
  have elt : decodeWords e < n := by rw [he.2]; exact Nat.mod_lt _ (by decide)
  wp_apply wp_scalar_mul e.arr d.arr he.1 canon.1 elt canon.2 as %ed %hed
  have bound : Limbs.valOf k.arr + Limbs.valOf ed.arr < 2*n := by
    have aSmall : Limbs.valOf k.arr < n := ac.2
    have edSmall : Limbs.valOf ed.arr < n := by
      change decodeWords ed < n
      rw [hed.2]
      exact Nat.mod_lt _ (by decide)
    omega
  wp_method_call
  wp_auto
  wp_apply wp_scalar_add k.arr ed.arr ac.1 hed.1 bound as %sum
  let z := Limbs.scalarAdd k.arr ed.arr
  wp_apply wp_signature r.arr z rl sum.1 as %sig %hsig
  ihave %sl := array_len _ _ _ _ $$ pre
  wp_method_call
  wp_auto
  wp_apply wp_preVerify pr sp pk.arr adaptor sig.arr pl aw (by omega) msg m hid expand98 convert98 convert66
    $$ [$ready $message] as message
  have prod : decodeWords ed = decodeWords e * decodeWords d % n := hed.2
  have total : decodeWords (array.mk 9 z) = (decodeWords k + decodeWords ed) % n := sum.2
  rw [total,prod,he.2,Nat.add_mod_mod,hk.2,value] at hsig

  -- A failed self-check discards the candidate signature.
  cases verified : preVerifyTriple sp pk.arr m adaptor sig.arr <;> wp_auto
  all_goals
    iapply HΦ
    iframe
    ipureintro
    simp only [preSignResult]
    rw [ite_eq_left ⟨small,nz,goodT⟩]
    refine ⟨pk,pub,?_⟩
    rw [ite_eq_right nonzero,ite_eq_right finiteR]
    refine ⟨r,hr.2,sig,hsig,?_⟩
    simp [verified]

end
end Perennial
