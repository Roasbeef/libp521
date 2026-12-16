import Group
import SessionInit
import SessionOptions
import KeyMethods
import XOnly
import Search
import ParseKeys
import Perennial.Proof.bytes.Compare

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr.musig2
open github_com.roasbeef.libp521.internal.curve (SigningGroup field scalar)
open P521 P521.Spec

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

-- Go compares all 66 bytes, including the parity bit.
def rosterLess (a b : RosterKey) := go.GoStringLt a.arr b.arr

theorem rosterOrder : slices.StrictWeakOrder rosterLess where
  strict_weak_order_irrefl a := slices.StrictWeakOrder_goStringLt.strict_weak_order_irrefl a.arr
  strict_weak_order_trans a b c := slices.StrictWeakOrder_goStringLt.strict_weak_order_trans a.arr b.arr c.arr
  strict_weak_order_equiv := by
    have h := slices.StrictWeakOrder_goStringLt.strict_weak_order_equiv
    exact ⟨fun a => h.refl a.arr,fun h' => h.symm h',fun h1 h2 => h.trans h1 h2⟩

def selectedKeys (xs : List GoSlice) := xs.getLast?.getD slice.nil

def orderedRoster (sort : Bool) (ks out : List RosterKey) :=
  if sort then ks.Perm out ∧ ∀ (i j : Nat) (a b : RosterKey),
    out[i]? = some a → out[j]? = some b → i < j → ¬ rosterLess b a
  else out = ks

private theorem valid_tag {q : Triple} {k : GoArray w8 67} (h : Compressed q k true) :
    k.arr[0]? ≠ some (W8 0) := by
  unfold Compressed at h
  split at h
  · cases h.1
  intro zero
  have first := congrArg (fun bs : Bytes => bs.toList[0]?) h.2
  simp [zero] at first
  change (0 : UInt8) = 2 + UInt8.ofNat (q.y * q.z^(p-2) % p % 2) at first
  rcases (show q.y * q.z^(p-2) % p % 2 = 0 ∨ q.y * q.z^(p-2) % p % 2 = 1 by omega)
    with bit | bit <;> rw [bit] at first <;> contradiction

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

def setsKeys (f : GoFunc) (keys : GoSlice) : IProp GF :=
  iprop(□ ∀ (l : Loc) (o : contextOptions) (Φ : val → IProp GF),
    l ↦ o -∗ ▷ (l ↦ contextOptions.mk keys o.tweaks' -∗ Φ #()) -∗
      WP (App (Val #f) (Val #l)) {{ Φ }})

-- A missing pointer and a zero-value public key both serialize to nil.
-- A packed point whose 66 bytes are all zero is present.
def signerKey (k : PublicKey) : Option RosterKey :=
  if k.key'.arr[0]? = some (W8 0) then none
  else some (array.mk 66 (packedSEC k.key'.arr))

def signerInput (pair : Loc × Option RosterKey) : IProp GF :=
  if pair.1 = Loc.null then iprop(⌜pair.2 = none⌝)
  else iprop(∃ k : PublicKey, pair.1 ↦ k ∗ ⌜pair.2 = signerKey k⌝)

def contextResult (key : Option PrivateKey) (sort : Bool) (inputs : List (Option RosterKey))
    (l : Loc) (err : GoInterface) : IProp GF :=
  let ks := inputs.map (·.getD (zero_val RosterKey))
  let bad := parseFailure l err (go!"invalid signing key")
  match key with
  | none => bad
  | some k => iprop(∃ (self : RosterKey) (ok : Bool),
      ⌜if wideValue k.key'.arr < n ∧ wideValue k.key'.arr ≠ 0 then
        Packed (Triple.accumulate (wideValue k.key'.arr) 105) self ok
      else ok = false ∧ self = zero_val RosterKey⌝ ∗
      if ok then
        if none ∈ inputs then parseFailure l err (go!"missing signer")
        else ∃ out : List RosterKey, ⌜orderedRoster sort ks out⌝ ∗
          if self ∈ out then ∃ (index : w64) (g : SigningGroup) (valid : Bool),
            ⌜0 ≤ sint.Z index ∧ out[(sint.Z index).toNat]? = some self⌝ ∗
            groupResult (internal.curve.Profile.mk (go!"SHAKE256")
              (functions crypto.sha3.SumSHAKE256 [])) Spec.shake out [] g valid ∗
            if valid then ∃ sl : GoSlice, sl ↦* out ∗ l ↦ Context.mk k sl index g ∗
              ⌜err = interface.nil ∧ ∀ a ∈ out, a.arr.length = 66⌝
            else parseFailure l err (go!"invalid signer roster")
          else parseFailure l err (go!"signing key missing from roster")
      else bad)

def contextKey (p : Loc) (key : Option PrivateKey) : IProp GF :=
  match key with
  | none => iprop(⌜p = Loc.null⌝)
  | some k => iprop(p ↦ k)

private theorem wp_signer_bytes (p : Loc) (b : Option RosterKey)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗ signerInput (p,b) }}
      (App (Val (p @!! go.GoType.PointerType PublicKey.ty @!! go!"SerializePacked")) (Val #()))
    {{ (s : GoSlice), RET #s; signerInput (p,b) ∗
      match b with
      | none => iprop(⌜s = slice.nil⌝)
      | some k => iprop(s ↦* k.arr ∗ ⌜s.len = W64 66⌝) }} := by
  wp_start_folded as input
  iunfold signerInput at input
  by_cases nil : p = Loc.null
  · subst p
    simp only [ite_true]
    icases input with %eq
    subst b
    wp_apply wp_serialize_packed_nil
    iapply HΦ
    iunfold signerInput
    simp only [ite_true]
    ipureintro
    exact ⟨True.intro,True.intro⟩
  simp only [ite_eq_right nil]
  icases input with ⟨%k,key,%eq⟩
  subst b
  wp_apply wp_serialize_packed p k (DFrac.own 1) convert66 $$ [$key] as %s ⟨key,bytes⟩
  iapply HΦ
  isplitl [key]
  · iunfold signerInput
    simp only [ite_eq_right nil]
    iexists k
    iframe
    ipureintro; rfl
  unfold signerKey
  split
  · iexact bytes
  icases bytes with ⟨data,%dims⟩
  simp only
  iframe
  ipureintro; exact dims.1

local notation "elt" => go.ArrayType 66 go.byte
local notation "rosterTy" => go.SliceType elt
variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]
variable [go.IsStrictlyComparable elt RosterKey]
variable [FuncUnfold slices.Index' [rosterTy,elt] (slices.Index.impl rosterTy elt)]

theorem wp_newContext (p : Loc) (key : Option PrivateKey) (sort : Bool) (opts : GoSlice)
    (fs : List GoFunc) (values : List GoSlice) (dq : DFrac) (count : fs.length = values.length)
    (ptrs : List Loc) (inputs : List (Option RosterKey)) (same : ptrs.length = inputs.length)
    (bound : inputs.length ≤ 2^62)
    (expand64 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 64))
    (expand66 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 66))
    (convert64 : SliceArraySpec (GF := GF) 64)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ musigReady (GF := GF) ∗ keysReady ∗
      isPkgInit (PROP := IProp GF) pkg_id.slices ∗ isPkgInit (PROP := IProp GF) pkg_id.bytes ∗
      contextKey p key ∗ opts ↦*{dq} fs ∗ ([∗list] pair ∈ fs.zip values, setsKeys pair.1 pair.2) ∗
      selectedKeys values ↦* ptrs ∗ ([∗list] pair ∈ ptrs.zip inputs, signerInput pair) }}
      (App (App (App (Val (@! NewContext)) (Val #p)) (Val #sort)) (Val #opts))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      contextKey p key ∗ opts ↦*{dq} fs ∗ selectedKeys values ↦* ptrs ∗
      ([∗list] pair ∈ ptrs.zip inputs, signerInput pair) ∗ contextResult key sort inputs l err }} := by
  let ks := inputs.map (·.getD (zero_val RosterKey))
  have totalInputs : ks.length = inputs.length := List.length_map _
  wp_start as ⟨#ready,#keysReadyH,#slicesPkg,#bytesPkg,priv,options,calls,source,roster⟩
  iunfold musigReady at ready
  icases ready with ⟨#pkg,#curve⟩
  ihave %dims := ownSlice_len _ _ _ $$ options
  wp_auto
  ihave HI : iprop(∃ (j : w64) (prev : GoFunc),
    "i" ∷ i_ptr ↦ j ∗ "opt" ∷ opt_ptr ↦ prev ∗
    "o" ∷ o_ptr ↦ contextOptions.mk (selectedKeys (values.take (sint.nat j))) slice.nil ∗
    "%range" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (fs.length : Int)⌝) $$ [i opt o]
  · iexists (W64 0),_
    rw [show contextOptions.mk (selectedKeys (values.take (sint.nat (W64 0)))) slice.nil =
      zero_val contextOptions by rfl]
    iframe
    ipureintro
    exact ⟨by word,by word⟩
  wp_for HI
  wp_if_destruct
  · have lt : sint.nat j < fs.length := by word
    obtain ⟨f,hf⟩ : ∃ f, fs[sint.nat j]? = some f := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨a,ha⟩ : ∃ a, values[sint.nat j]? = some a :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have hz : (fs.zip values)[sint.nat j]? = some (f,a) := by
      simp [List.getElem?_zip_eq_some,hf,ha]
    simp only [ite_eq_left (And.intro range.1 Hif)]
    wp_apply wp_load_slice_index opts _ fs dq f range.1 $$ [options] as options
    · iframe; ipureintro; exact hf
    icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hz).1 $$ calls with ⟨call,restore⟩
    iunfold setsKeys at call
    icases call with #call
    wp_bind (App (Val #f) _)
    iapply call $$ o
    imodintro
    iintro o
    ihave proof : (setsKeys (GF := GF) f a) $$ []
    · iunfold setsKeys
      imodintro
      iexact call
    ispecialize restore $$ %(f,a) proof
    have same : (fs.zip values).set (sint.nat j) (f,a) = fs.zip values := by
      obtain ⟨bound,he⟩ := List.getElem?_eq_some_iff.mp hz
      rw [← he]
      exact List.set_getElem_self bound
    rw [same]
    wp_auto
    wp_for_post
    iframe
    iexists (j + W64 1),f
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one,ha]
    simp only [selectedKeys,Option.toList_some,List.getLast?_append,List.getLast?_singleton]
    iframe
    ipureintro
    word
  have done : sint.nat j = values.length := by word
  rw [done,List.take_length]
  ihave #keyPkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 $$ []
  · iunfold keysReady at keysReadyH
    icases keysReadyH with ⟨init,_⟩
    iexact init
  cases key
  · iunfold contextKey at priv
    icases priv with %hp
    subst p
    wp_apply wp_pubKey_nil
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
    iapply HΦ
    iframe
    iunfold contextKey
    isplitr
    · ipureintro; rfl
    iunfold contextResult
    iunfold parseFailure
    iexists e
    iframe
    ipureintro; exact ⟨rfl,rfl⟩
  rename_i k
  iunfold contextKey at priv
  wp_apply wp_pubKey p k (DFrac.own 1) $$ [$keysReadyH $priv] as %l ⟨priv,%sec,%ok,%result,pubSelf⟩
  cases ok
  · simp only [Bool.false_eq_true,ite_false]
    icases pubSelf with %hl
    subst l
    wp_auto
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
    iapply HΦ
    iunfold contextKey
    iframe
    iunfold contextResult
    iexists (zero_val RosterKey),false
    isplitr
    · ipureintro
      split at result
      · rename_i good
        rw [ite_eq_left good]
        unfold Compressed at result
        split at result
        · rename_i bad
          simp [Packed,bad]
        cases result.1
      · rename_i bad
        rw [ite_eq_right bad]
        exact ⟨rfl,rfl⟩
    simp only [Bool.false_eq_true,ite_false]
    iunfold parseFailure
    iexists e
    iframe
    ipureintro; exact ⟨rfl,rfl⟩
  simp only [ite_true]
  have live : wideValue k.key'.arr < n ∧ wideValue k.key'.arr ≠ 0 := by
    split at result
    · assumption
    cases result.1
  rw [ite_eq_left live] at result
  have tag := valid_tag result
  let self := array.mk 66 (packedSEC sec.arr)
  have hself : (if wideValue k.key'.arr < n ∧ wideValue k.key'.arr ≠ 0 then
      Packed (Triple.accumulate (wideValue k.key'.arr) 105) self true
    else true = false ∧ self = zero_val RosterKey) := by
    rw [ite_eq_left live]
    exact packedSEC_compressed result
  ihave %hl := typedPointsto_not_null _ _ _ $$ pubSelf
  rw [decide_eq_false hl]
  wp_auto
  iStructNamed o
  irename keys => header
  irename : (iprop(True) : IProp GF) => unused
  ihave %nd := ownSlice_len _ _ _ $$ source
  wp_apply wp_slice_make2 (V := RosterKey) (selectedKeys values).len $$ [] as %keys ⟨dest,-⟩
  · ipureintro; exact nd.2
  ihave %kd := ownSlice_len _ _ _ $$ dest
  simp only [List.length_replicate] at kd
  have size : keys.len = (selectedKeys values).len := by word
  rename_i slot
  irename : (slot ↦ zero_val w64 : IProp GF) => cursor
  -- Copy each present signer into a new slice before sorting. The
  -- prefix records both the bytes and the absence of nil pointers.
  ihave HK : iprop(∃ (j idx : w64) (prev : Loc) (out : List RosterKey),
    "i" ∷ i_ptr ↦ j ∗ "cursor" ∷ slot ↦ idx ∗ "k" ∷ k_ptr ↦ prev ∗ "dest" ∷ keys ↦* out ∗
    "%range" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (ks.length : Int)⌝ ∗
    "%len" ∷ ⌜out.length = ks.length⌝ ∗
    "%copied" ∷ ⌜∀ a, a < sint.nat j → inputs[a]? ≠ some none ∧ out[a]? = ks[a]? ∧
      ∀ b, ks[a]? = some b → b.arr.length = 66⌝) $$ [i cursor k dest]
  · iexists (W64 0),_,_,(List.replicate (sint.nat (selectedKeys values).len) (zero_val RosterKey))
    iframe
    ipureintro
    exact ⟨by word,by rw [List.length_replicate]; word,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  wp_for HK
  wp_if_destruct
  · have within : sint.nat j < ptrs.length := by word
    let pk := ptrs[sint.nat j]
    have hp : ptrs[sint.nat j]? = some pk := List.getElem?_eq_getElem within
    obtain ⟨val,hv⟩ : ∃ v, inputs[sint.nat j]? = some v :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have hz : (ptrs.zip inputs)[sint.nat j]? = some (pk,val) := by
      simp [List.getElem?_zip_eq_some,hp,hv]
    simp only [ite_eq_left (And.intro range.1 Hif)]
    wp_apply wp_load_slice_index _ _ ptrs (DFrac.own 1) pk range.1 $$ [source] as source
    · iframe; ipureintro; exact hp
    icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hz).1 $$ roster with ⟨entry,restore⟩
    wp_apply wp_signer_bytes pk val convert66 $$ [$entry] as %enc ⟨entry,raw⟩
    ispecialize restore $$ %(pk,val) [entry]
    · iexact entry
    have replace : (ptrs.zip inputs).set (sint.nat j) (pk,val) = ptrs.zip inputs := by
      obtain ⟨bound,h⟩ := List.getElem?_eq_some_iff.mp hz
      rw [← h]
      exact List.set_getElem_self bound
    rw [replace]
    cases val
    · icases raw with %nil
      subst enc
      wp_auto
      have miss : none ∈ inputs := List.mem_of_getElem? hv
      wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
      wp_for_post
      iapply HΦ
      iunfold contextKey
      iframe
      iunfold contextResult
      iexists self,true
      isplitr
      · ipureintro; exact hself
      rw [ite_eq_left rfl,ite_eq_left miss]
      iunfold parseFailure
      iexists e
      iframe
      ipureintro; exact ⟨rfl,rfl⟩
    rename_i b
    icases raw with ⟨raw,%lens⟩
    have nonnil : enc ≠ slice.nil := by
      intro nil
      rw [nil] at lens
      contradiction
    rw [decide_eq_false nonnil]
    wp_auto
    have hb : ks[sint.nat j]? = some b := by simp [ks,hv]
    ihave %width := ownSlice_len _ _ _ $$ raw
    have kb : b.arr.length = 66 := by word
    wp_apply convert66 _ _ (DFrac.own 1) kb $$ raw as raw
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z keys.len by word),
      show ((66 : Nat) : Int) = 66 by rfl]
    have small : sint.nat j < ks.length := by omega
    have less : sint.Z j < (ks.length : Int) := by change (sint.Z j).toNat < _ at small; omega
    wp_apply wp_store_slice_index keys _ out b $$ [dest] as dest
    · iframe; ipureintro; exact ⟨range.1,by rw [len];exact less⟩
    wp_for_post
    iframe
    iexists (j+W64 1),j,pk,(out.set (sint.nat j) b)
    iframe
    ipureintro
    refine ⟨by rw [show sint.Z (j+W64 1) = sint.Z j + 1 by word]; omega,by simpa,?_⟩
    intro i lt
    by_cases eq : sint.nat j = i
    · subst i
      rw [hv,hb]
      refine ⟨by simp,by simp [len,show sint.nat j < ks.length by omega],?_⟩
      intro y hy
      rwa [← Option.some.inj hy]
    simpa [eq] using copied i (by word)
  have total : sint.nat j = ks.length := by word
  rw [total] at copied
  have present : none ∉ inputs := by
    intro mem
    obtain ⟨a,ha,ea⟩ := List.getElem_of_mem mem
    exact (copied a (by omega)).1 ((List.getElem?_eq_getElem ha).trans (congrArg some ea))
  have width : ∀ a ∈ ks, a.arr.length = 66 := by
    intro a mem
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    exact (copied i hi).2.2 _ (List.getElem?_eq_getElem hi)
  have eq : out = ks := by
    apply List.ext_getElem len
    intro a ha h
    exact Option.some.inj ((List.getElem?_eq_getElem ha).symm.trans
      ((copied a h).2.1.trans (List.getElem?_eq_getElem h)))
  subst out
  -- The sorting proof supplies a permutation. The comparator's
  -- negative result is exactly lexicographic order on the byte lists.
  wp_if_join (fun ret => (iprop(⌜ret = executeVal⌝ ∗ keys_ptr ↦ keys ∗
    ∃ sorted : List RosterKey, keys ↦* sorted ∗ ⌜orderedRoster sort ks sorted⌝) : IProp GF))
    with [keys dest]
  · iframe
    ipureintro; simp [orderedRoster]
  · wp_apply slices.wp_SortFunc (Et := elt) (S := rosterTy) rosterLess keys _ ks rosterOrder
      $$ [dest] as %sorted ⟨dest,%perm,%order⟩
    · iframe
      isplitr
      · ipureintro; rw [totalInputs]; exact bound
      iunfold slices.cmpImplements
      iintro %a %b
      imodintro
      iintro %post _ cont
      wp_auto
      ihave %al := array_len _ _ _ _ $$ a
      ihave %bl := array_len _ _ _ _ $$ b
      change (66 : Int) = ↑a.arr.length at al
      change (66 : Int) = ↑b.arr.length at bl
      simp only [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,
        show W64 66 - W64 0 = W64 66 by rfl]
      ihave left := slice_array a_ptr 66 a (by omega) $$ a
      ihave right := slice_array b_ptr 66 b (by omega) $$ b
      wp_apply bytes.Compare.wp_proof _ _ (DFrac.own 1) (DFrac.own 1) a.arr b.arr
        $$ [$bytesPkg $left $right] as ⟨_,_⟩
      iapply cont
      ipureintro
      unfold bytes.compareResult rosterLess
      split
      · exact iff_of_true (by decide) (by assumption)
      · split <;> exact iff_of_false (by decide) (by assumption)
    iframe
    ipureintro
    exact ⟨rfl,perm,order⟩
  iintro %ret ⟨%he,keys,%sorted,dest,%order⟩
  subst ret
  have valid : ∀ a ∈ sorted, a.arr.length = 66 := by
    unfold orderedRoster at order
    split at order
    · exact fun a h => width a (order.1.mem_iff.mpr h)
    · rwa [order]
  wp_auto
  wp_apply wp_serialize_packed l (PublicKey.mk sec) (DFrac.own 1) convert66 $$ [$pubSelf]
    as %enc ⟨-,raw⟩
  simp only [ite_eq_right tag]
  icases raw with ⟨raw,%lens⟩
  ihave %widthSelf := ownSlice_len _ _ _ $$ raw
  have sw : self.arr.length = 66 := by unfold self; word
  wp_apply convert66 _ _ (DFrac.own 1) sw $$ raw as raw
  rw [show ((66 : Nat) : Int) = 66 by rfl]
  wp_apply wp_slice_index (S := rosterTy) (E := elt) keys (DFrac.own 1) sorted self
    $$ [$slicesPkg $dest] as %index ⟨dest,%found⟩
  wp_if_destruct
  · have absent : self ∉ sorted := (found.resolve_right (fun h => by word)).2
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
    iapply HΦ
    iunfold contextKey
    iframe
    iunfold contextResult
    iexists self,true
    rw [ite_eq_left rfl,ite_eq_right present]
    isplitr
    · ipureintro; exact hself
    iexists sorted
    rw [ite_eq_right absent]
    isplitr
    · ipureintro; exact order
    iunfold parseFailure
    iexists e
    iframe
    ipureintro; exact ⟨rfl,rfl⟩
  obtain ⟨pos,mine,_⟩ := found.resolve_left (fun h => by word)
  have member := List.mem_of_getElem? mine
  ihave #curvePkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at curve
    icases curve with ⟨init,_⟩
    iexact init
  wp_apply wp_shakeProfile
  wp_apply wp_group (internal.curve.Profile.mk (go!"SHAKE256") (functions crypto.sha3.SumSHAKE256 []))
    Spec.shake keys slice.nil sorted [] valid rfl expand64 expand66 convert64 convert66
    $$ [dest] as %g %ok ⟨dest,-,groupRes⟩
  · iframe
    iapply ownSlice_nil
  cases ok
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
    iapply HΦ
    iunfold contextKey
    iframe
    iunfold contextResult
    iexists self,true
    rw [ite_eq_left rfl,ite_eq_right present]
    isplitr
    · ipureintro; exact hself
    iexists sorted
    rw [ite_eq_left member]
    isplitr
    · ipureintro; exact order
    iexists index,g,false
    iframe
    isplitr
    · ipureintro; exact ⟨pos,mine⟩
    simp only [Bool.false_eq_true,ite_false]
    iunfold parseFailure
    iexists e
    iframe
    ipureintro; exact ⟨rfl,rfl⟩
  wp_auto
  ihave HT : iprop("i" ∷ i_ptr ↦ (W64 0)) $$ [i]
  · iframe
  wp_for HT
  iapply HΦ
  iunfold contextKey
  iframe
  iunfold contextResult
  iexists self,true
  rw [ite_eq_left rfl,ite_eq_right present]
  isplitr
  · ipureintro; exact hself
  iexists sorted
  rw [ite_eq_left member]
  isplitr
  · ipureintro; exact order
  iexists index,g,true
  rw [ite_eq_left rfl]
  iframe
  ipureintro
  exact ⟨⟨pos,mine⟩,rfl,valid⟩
end
end Perennial
