import WeightedRows
import VerifyPublic
import NewPrivateKey

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr
open github_com.roasbeef.libp521.internal.curve (Equation field scalar)
open P521
open P521.Spec hiding Equation

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

theorem wp_batch_empty (items : GoSlice) (rand : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗
      items ↦* ([] : List BatchItem) }}
      (App (App (Val (@! BatchVerify)) (Val #items)) (Val #rand))
    {{ RET (PairV #false #interface.nil); items ↦* ([] : List BatchItem) }} := by
  wp_start as input
  ihave %dims := ownSlice_len _ _ _ $$ input
  have len : items.len = W64 0 := by simp at dims; word
  wp_auto
  rw [len]
  wp_auto
  iapply HΦ
  iframe

-- Each item supplies its own key, signature and message resources.
-- The nil cases need no ownership of the missing object.
structure BatchInput [GooseExts] where
  item : BatchItem
  tag : w8
  key : List w8
  sig : List w8
  msg : List w8
  keyLen : key.length = 66
  sigLen : sig.length = 132

-- PublicKey stores SEC bytes. The verifier and each batch row use
-- the packed encoding of that same point.
abbrev BatchInput.packedKey (x : BatchInput) : List w8 :=
  packedSEC (x.tag :: x.key)

omit [GooseSemantics] [GooseInterp] go_gctx in
theorem BatchInput.packedKeyLen (x : BatchInput) : x.packedKey.length = 66 :=
  packedSEC_len x.tag x.key x.keyLen

def itemData (x : BatchInput) : IProp GF :=
  iprop((if x.item.PubKey' = Loc.null then True else
      x.item.PubKey' ↦ PublicKey.mk (array.mk 67 (x.tag :: x.key))) ∗
    (if x.item.Signature' = Loc.null then True else
      x.item.Signature' ↦ Signature.mk (array.mk 132 x.sig)) ∗
    x.item.Message' ↦* x.msg)

def itemMissing (x : BatchInput) : Bool :=
  decide (x.item.PubKey' = Loc.null ∨ x.tag = W8 0 ∨ x.item.Signature' = Loc.null)

def itemRow (x : BatchInput) :=
  if itemMissing x then none else prepareRow Spec.shake x.packedKey x.msg x.sig

variable [go.IsStrictlyComparable field.ty field]
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]

theorem wp_batch_one (items : GoSlice) (rand : GoInterface) (x : BatchInput)
    (expand32 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ schnorrReady (GF := GF) ∗ items ↦* [x.item] ∗ itemData x }}
      (App (App (Val (@! BatchVerify)) (Val #items)) (Val #rand))
    {{ RET (PairV #(if itemMissing x then false else verifyTriple Spec.shake x.packedKey x.msg x.sig)
         #interface.nil); items ↦* [x.item] ∗ itemData x }} := by
  wp_start as ⟨#ready,input,data⟩
  ihave %dims := ownSlice_len _ _ _ $$ input
  have len : items.len = W64 1 := by simp at dims; word
  wp_auto
  rw [len]
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z items.len by word)]
  wp_apply wp_load_slice_index items _ [x.item] (DFrac.own 1) x.item (by change 0 ≤ sint.Z (W64 0); decide)
    $$ [input] as input
  · iframe; ipureintro; rfl
  iunfold itemData at data
  icases data with ⟨key,sig,msg⟩
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr $$ []
  · iunfold schnorrReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  by_cases nilKey : x.item.PubKey' = Loc.null
  · rw [nilKey]
    wp_apply wp_verify_nil_key
    simp only [itemMissing,nilKey,true_or,decide_true,ite_true]
    iapply HΦ
    iunfold itemData
    simp only [ite_eq_left nilKey]
    iframe
  rw [ite_eq_right nilKey]
  by_cases nilSig : x.item.Signature' = Loc.null
  · rw [nilSig]
    wp_apply wp_verify_nil_signature _ _ _ convert66 $$ [$key] as key
    simp only [itemMissing,nilSig,_root_.or_true,decide_true,ite_true]
    iapply HΦ
    iunfold itemData
    simp only [ite_eq_right nilKey,ite_eq_left nilSig]
    iframe
  rw [ite_eq_right nilSig]
  wp_apply wp_public_verify _ _ x.tag x.key x.sig x.keyLen x.sigLen _ x.msg
    expand32 convert32 convert66 $$ [$ready $key $sig $msg] as ⟨key,sig,msg⟩
  simp only [itemMissing,nilKey,nilSig,_root_.false_or,_root_.or_false,decide_eq_true_eq]
  iapply HΦ
  iunfold itemData
  simp only [ite_eq_right nilKey,ite_eq_right nilSig]
  iframe
def prepared (xs : List BatchInput) (rs : List Equation) (count : Nat) :=
  ∀ j, j < count → ∀ x, xs[j]? = some x →
    ∃ e row, rs[j]? = some e ∧ itemRow x = some row ∧ RowEncodes e row

def batchErr (ok : Bool) (err : GoInterface) (reason : GoString) : IProp GF :=
  iprop(⌜ok = false⌝ ∗ parseFailure Loc.null err reason)

def unitCoefficient : Coefficient :=
  array.mk 66 ((List.replicate 66 (W8 0)).set 65 (W8 1))

def drawWeight (ys : List w8) : Coefficient := array.mk 66 (maskSecret ys)

def goodDraw (ys : List w8) : Prop :=
  drawWeight ys ≠ zero_val Coefficient ∧ wideValue (maskSecret ys) < n

instance (ys : List w8) : Decidable (goodDraw ys) := by
  unfold goodDraw
  infer_instance

-- A malformed row returns before the first read. Otherwise the reader
-- state tracks the raw bytes for each draw, before masking. A failed
-- read keeps ReadFull's error and the bytes it actually consumed.
def batchOutcome (xs : List BatchInput) (rand : GoInterface)
    (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF)
    (start : List w8) (eof unexpected : GoInterface) (ok : Bool) (err : GoInterface) : IProp GF :=
  iprop((⌜(∃ x ∈ xs, itemRow x = none) ∧ ok = false ∧ err = interface.nil⌝ ∗ S start) ∨
    ∃ rs : List Equation, ⌜rs.length = xs.length ∧ prepared xs rs xs.length⌝ ∗
      if rand = interface.nil then S start ∗ batchErr ok err (go!"missing batch randomness")
      else ∃ draws : List (List w8),
        ⌜∀ y ∈ draws, y.length = 66 ∧ goodDraw y⌝ ∗
        if draws.length + 1 = xs.length then
          S (start ++ draws.flatten) ∗
          ⌜err = interface.nil ∧ BatchResult rs (unitCoefficient :: draws.map drawWeight) ok⌝
        else ⌜draws.length + 1 < xs.length⌝ ∗
          ∃ (ys : List w8) (readErr : GoInterface),
            S ((start ++ draws.flatten) ++ ys) ∗
            io.readFullRes E eof unexpected (start ++ draws.flatten) ys 66 readErr ∗
            if readErr = interface.nil then
              ⌜¬goodDraw ys⌝ ∗ batchErr ok err (go!"invalid batch coefficient")
            else ⌜ok = false ∧ err = readErr⌝)

variable [go.IsStrictlyComparable scalar.ty scalar]

theorem wp_batch_many (items : GoSlice) (xs : List BatchInput)
    (lo : 2 ≤ xs.length) (hi : xs.length < 2^62)
    (expand32 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (rand : GoInterface) (Pre : List w8 → Nat → Prop) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (start : List w8)
    (eof : GoInterface) (unexpected : GoInterfaceOk)
    (ready : ∀ bs ys : List w8, ys.length < 66 → Pre (bs ++ ys) (66 - ys.length)) :
    {{ schnorrReady (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      items ↦* xs.map BatchInput.item ∗ ([∗list] x ∈ xs, itemData x) ∗
      (match rand with
        | .nil => True
        | .ok reader => io.readerOk reader Pre S E) ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ (interface.ok unexpected) ∗
      S start }}
      (App (App (Val (@! BatchVerify)) (Val #items)) (Val #rand))
    {{ (ok : Bool) (err : GoInterface), RET (PairV #ok #err);
      items ↦* xs.map BatchInput.item ∗ ([∗list] x ∈ xs, itemData x) ∗
      batchOutcome xs rand S E start eof (interface.ok unexpected) ok err }} := by
  wp_start as ⟨#init,#ioPkg,input,contents,reader,#eof,#unexpected,state⟩
  iunfold schnorrReady at init
  icases init with ⟨#pkg,#curve⟩
  ihave #initialized : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at curve
    icases curve with ⟨init,_⟩
    iexact init
  ihave %dims := ownSlice_len _ _ _ $$ input
  simp only [List.length_map] at dims
  wp_auto
  rw [decide_eq_false (show items.len ≠ W64 0 by word)]
  wp_auto
  rw [decide_eq_false (show items.len ≠ W64 1 by word)]
  wp_auto
  wp_apply wp_shakeProfile
  wp_apply wp_slice_make2 (V := Equation) items.len $$ [] as %rows ⟨dest,-⟩
  · ipureintro; exact dims.2
  ihave %olen := ownSlice_len _ _ _ $$ dest
  simp only [List.length_replicate] at olen
  have size : rows.len = items.len := by word
  rename_i slot
  irename : (slot ↦ zero_val w64 : IProp GF) => cursor
  -- The prepared prefix follows the original order and preserves the
  -- caller's items. No reader operation occurs inside this loop.
  ihave HI : iprop(∃ (j idx : w64) (prev : BatchItem) (rs : List Equation),
    "i" ∷ i_ptr ↦ j ∗ "cursor" ∷ slot ↦ idx ∗ "item" ∷ item_ptr ↦ prev ∗
    "dest" ∷ rows ↦* rs ∗
    "%range" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (xs.length : Int)⌝ ∗
    "%len" ∷ ⌜rs.length = xs.length⌝ ∗
    "%hrows" ∷ ⌜prepared xs rs (sint.nat j)⌝) $$ [i cursor item dest]
  · iexists (W64 0),_,_,(List.replicate (sint.nat items.len) (zero_val Equation))
    iframe
    ipureintro
    exact ⟨by word,by rw [List.length_replicate]; word,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  wp_for HI
  wp_if_destruct
  · have within : sint.nat j < xs.length := by word
    let x := xs[sint.nat j]
    have hx : xs[sint.nat j]? = some x := List.getElem?_eq_getElem within
    simp only [ite_eq_left (And.intro range.1 Hif)]
    wp_apply wp_load_slice_index items _ _ (DFrac.own 1) x.item range.1 $$ [input] as input
    · iframe; ipureintro; simp [List.getElem?_map,hx]
    icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hx).1 $$ contents with ⟨entry,restore⟩
    ihave %nn := typedPointsto_not_null _ _ _ $$ item
    iStructNamed item
    by_cases noKey : x.item.PubKey' = Loc.null
    · rw [noKey]
      wp_apply wp_serialize_x_nil
      wp_for_post
      ispecialize restore $$ %x entry
      rw [show xs.set (sint.nat j) x = xs from List.set_getElem_self within]
      iapply HΦ
      iframe
      iunfold batchOutcome
      ileft
      iframe
      ipureintro
      exact ⟨⟨x,List.getElem_mem within,by simp [itemRow,itemMissing,noKey]⟩,rfl,rfl⟩
    iunfold itemData at entry
    icases entry with ⟨key,sig,msg⟩
    rw [ite_eq_right noKey]
    wp_apply wp_serialize_x _ _ (DFrac.own 1) convert66 $$ [$pkg $key] as %sl ⟨key,encoded⟩
    simp only [List.getElem?_cons_zero,Option.some.injEq]
    by_cases tag : x.tag = W8 0
    · rw [ite_eq_left tag]
      icases encoded with %nilX
      rw [nilX]
      wp_auto
      wp_for_post
      ispecialize restore $$ %x [key sig msg]
      · iunfold itemData
        rw [ite_eq_right noKey]
        iframe
      rw [show xs.set (sint.nat j) x = xs from List.set_getElem_self within]
      iapply HΦ
      iframe
      iunfold batchOutcome
      ileft
      iframe
      ipureintro
      exact ⟨⟨x,List.getElem_mem within,by simp [itemRow,itemMissing,tag]⟩,rfl,rfl⟩
    rw [ite_eq_right tag]
    icases encoded with ⟨bytes,%info⟩
    have nz : sl ≠ slice.nil := by
      intro eq
      rw [eq] at info
      exact (by decide : W64 0 ≠ W64 66) info.1
    rw [decide_eq_false nz]
    wp_auto
    by_cases noSig : x.item.Signature' = Loc.null
    · rw [decide_eq_true noSig]
      wp_auto
      wp_for_post
      ispecialize restore $$ %x [key sig msg]
      · iunfold itemData
        rw [ite_eq_right noKey]
        iframe
      rw [show xs.set (sint.nat j) x = xs from List.set_getElem_self within]
      iapply HΦ
      iframe
      iunfold batchOutcome
      ileft
      iframe
      ipureintro
      exact ⟨⟨x,List.getElem_mem within,by simp [itemRow,itemMissing,noSig]⟩,rfl,rfl⟩
    rw [decide_eq_false noSig,ite_eq_right noSig]
    wp_auto
    ihave %ns := typedPointsto_not_null _ _ _ $$ sig
    iStructNamed sig
    wp_apply convert66 sl _ (DFrac.own 1) x.packedKeyLen $$ bytes as bytes
    wp_method_call
    wp_auto
    wp_apply wp_prepareEquation (internal.curve.Profile.mk (go!"SHAKE256")
      (functions crypto.sha3.SumSHAKE256 [])) Spec.shake x.packedKey x.sig x.packedKeyLen x.sigLen
      x.item.Message' x.msg rfl expand32 convert32 convert66 $$ [$curve $msg] as %e %ok ⟨msg,%he⟩
    ispecialize restore $$ %x [key data msg]
    · iunfold itemData
      rw [ite_eq_right noKey,ite_eq_right noSig]
      iframe
      iapply typedPointsto_combine _ _ _ ns
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    rw [show xs.set (sint.nat j) x = xs from List.set_getElem_self within]
    have model : itemRow x = prepareRow Spec.shake x.packedKey x.msg x.sig := by
      simp only [itemRow,itemMissing,noKey,noSig,tag,_root_.or_self,decide_false,Bool.false_eq_true,ite_false]
    split at he
    case h_1 =>
      rename_i bad
      obtain ⟨rfl,_⟩ := he
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      iunfold batchOutcome
      ileft
      iframe
      ipureintro
      exact ⟨⟨x,List.getElem_mem within,model.trans bad⟩,rfl,rfl⟩
    rename_i row good
    obtain ⟨rfl,henc⟩ := he
    wp_auto
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z rows.len by word)]
    wp_apply wp_store_slice_index rows _ rs e $$ [dest] as dest
    · iframe; ipureintro; word
    wp_for_post
    iframe
    iexists (j + W64 1),j,x.item,(rs.set (sint.nat j) e)
    iframe
    isplitl [PubKey Message Signature]
    · iapply typedPointsto_combine _ _ _ nn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    refine ⟨by word,by simpa,?_⟩
    intro i lt w hw
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word] at lt
    by_cases eq : sint.nat j = i
    · subst i
      rw [hx] at hw
      obtain rfl := Option.some.inj hw
      exact ⟨e,row,by simp [len,within],model.trans good,henc⟩
    obtain ⟨q,t,hr,ht,he⟩ := hrows i (by omega) w hw
    exact ⟨q,t,by simp [eq,hr],ht,he⟩
  have done : sint.nat j = xs.length := by word
  rw [done] at hrows
  cases rand
  case nil =>
    wp_auto
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
    iapply HΦ
    iframe
    iunfold batchOutcome
    iright
    iexists rs
    simp only [ite_true]
    iframe
    isplitr
    · ipureintro; exact ⟨len,hrows⟩
    iunfold batchErr
    isplitr
    · ipureintro; rfl
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  rename_i source
  wp_auto
  wp_apply wp_slice_make2 (V := Coefficient) rows.len $$ [] as %weights ⟨values,-⟩
  · ipureintro; exact olen.2
  ihave %wnd := ownSlice_len _ _ _ $$ values
  simp only [List.length_replicate] at wnd
  have wsize : weights.len = items.len := by word
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z weights.len by word)]
  wp_auto
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : xs.length ≠ 0)
  rw [show sint.nat rows.len = k+1 by word,List.replicate_succ]
  icases ownSlice_elem_acc (sint.Z (W64 0)) (zero_val Coefficient) weights (DFrac.own 1) _
    (by decide) (by rfl) $$ values with ⟨first,backW⟩
  icases array_acc (V := w8) _ (sint.Z (W64 65)) _ 66 (zero_val Coefficient)
    (W8 0) (by decide) (by rfl) $$ first with ⟨last,back⟩
  wp_auto
  ispecialize back $$ last
  ispecialize backW $$ back
  icases reader with #read
  -- The first coefficient is one. Each subsequent entry comes from
  -- exactly one complete 66-byte draw.
  ihave HW : iprop(∃ (j : w64) (draws : List (List w8)) (rest : List Coefficient),
    "i" ∷ i_ptr ↦ j ∗ "state" ∷ S (start ++ draws.flatten) ∗
    "values" ∷ weights ↦* (unitCoefficient :: (draws.map drawWeight ++ rest)) ∗
    "%bounds" ∷ ⌜1 ≤ sint.Z j ∧ sint.Z j ≤ (xs.length : Int)⌝ ∗
    "%used" ∷ ⌜draws.length + 1 = sint.nat j⌝ ∗
    "%good" ∷ ⌜∀ y ∈ draws, y.length = 66 ∧ goodDraw y⌝) $$ [i state backW]
  · iexists (W64 1),[],(List.replicate k (zero_val Coefficient))
    simp only [List.flatten_nil,List.append_nil,List.map_nil,List.nil_append]
    isplitl [i]
    · iframe
    isplitl [state]
    · iframe
    isplitl [backW]
    · rw [show (zero_val Coefficient :: List.replicate k (zero_val Coefficient)).set
          (sint.Z (W64 0)).toNat (array.mk 66 ((zero_val Coefficient).arr.set
            (sint.Z (W64 65)).toNat (W8 1))) =
          unitCoefficient :: List.replicate k (zero_val Coefficient) by rfl]
      iframe
    ipureintro
    exact ⟨by word,rfl,by simp⟩
  wp_for HW
  wp_if_destruct
  · let prior := start ++ draws.flatten
    let zeros := List.replicate 66 (W8 0)
    rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 66 - W64 0 = W64 66 by rfl]
    rw [show zero_val (GoArray w8 66) = array.mk 66 zeros by rfl]
    ihave data := slice_array buf_ptr 66 (array.mk 66 zeros) (by simp [zeros]) $$ buf
    wp_apply io.wp_ReadFull source Pre S E prior _ zeros eof (interface.ok unexpected) $$
      [$read $eof $unexpected $state $data] as %nread %err ⟨%ys,%readlen,buf,state,#result⟩
    · ipureintro; exact ready prior
    rw [show zeros.length = 66 by rfl]
    have lt : sint.Z j < sint.Z rows.len := by simpa using Hif
    have room : draws.length + 1 < xs.length := by word
    cases err
    · rename_i failure
      wp_auto
      wp_for_post
      iapply HΦ
      iframe
      iunfold batchOutcome
      iright
      iexists rs
      simp only [reduceCtorEq,ite_false]
      isplitr
      · ipureintro; exact ⟨len,hrows⟩
      iexists draws
      rw [ite_eq_right (Nat.ne_of_lt room)]
      isplitr
      · ipureintro; exact good
      isplitr
      · ipureintro; exact room
      iexists ys,interface.ok failure
      simp only [reduceCtorEq,ite_false]
      iframe result
      iframe
      ipureintro; simp
    -- ReadFull can return nil only after filling the entire buffer.
    -- This is the first point where Go can mask the first byte.
    ihave %full : (⌜ys.length = 66⌝ : IProp GF) $$ []
    · iunfold io.readFullRes at result
      icases result with (%success | ⟨%e,%bad,_⟩)
      · ipureintro; exact success.1
      exfalso
      by_cases last : e = eof ∧ ys ≠ []
      · have clash := bad.2.2.1 last
        contradiction
      exact bad.2.1 (bad.2.2.2 last).symm
    wp_auto
    rw [ownSlice_unseal]
    iunfold ownSliceDef at buf
    icases buf with (%bad | ⟨bytes,-⟩)
    · have h := congrArg (fun x : GoSlice => x.len) bad.1
      exact False.elim ((by decide : W64 66 ≠ W64 0) h)
    rw [show sint.Z (W64 66) = 66 by rfl,show zeros.drop ys.length = [] by simp [zeros,full],
        List.append_nil]
    -- Only the low bit of the first byte belongs to the 521-bit sample.
    obtain _ | ⟨x,xs⟩ := ys
    · contradiction
    rw [show sint.Z (W64 0) = 0 by rfl]
    icases array_acc (V := w8) buf_ptr 0 _ 66 (array.mk 66 (x :: xs)) x
      (by decide) (by rfl) $$ bytes with ⟨slot,back⟩
    wp_auto
    ispecialize back $$ slot
    have len' : (maskSecret (x :: xs)).length = 66 := by simpa [maskSecret] using full
    have eq : (array.mk 66 (x :: xs)).arr.set (Int.toNat 0) (x &&& W8 1) = maskSecret (x :: xs) := rfl
    rw [eq]
    wp_auto
    by_cases z : array.mk 66 (maskSecret (x :: xs)) = zero_val Coefficient
    case' pos =>
      rw [decide_eq_true z]
      wp_auto
      have bad : ¬goodDraw (x :: xs) := fun h => h.1 z
    case' neg =>
      rw [decide_eq_false z]
      wp_auto
      wp_apply wp_ValidScalar _ len'
      by_cases small : wideValue (maskSecret (x :: xs)) < n
      case pos =>
        rw [decide_eq_true small]
        wp_auto
        rw [← ownSlice_unseal]
        ihave %wlen := ownSlice_len _ _ _ $$ values
        simp only [List.length_cons,List.length_append,List.length_map] at wlen
        rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z weights.len by word)]
        wp_apply wp_store_slice_index weights _ _ (array.mk 66 (maskSecret (x :: xs)))
          $$ [values] as values
        · iframe; ipureintro
          simp only [List.length_cons,List.length_append,List.length_map]
          word
        wp_for_post
        iframe
        iexists (j + W64 1),(draws ++ [x :: xs]),rest.tail
        have eqset : (unitCoefficient :: (draws.map drawWeight ++ rest)).set
            (sint.Z j).toNat (array.mk 66 (maskSecret (x :: xs))) =
            unitCoefficient :: ((draws ++ [x :: xs]).map drawWeight ++ rest.tail) := by
          rw [show (sint.Z j).toNat = draws.length + 1 from used.symm,List.set_cons_succ,
            List.set_append_right _ _ (by simp)]
          cases rest with
          | nil => simp at wlen; word
          | cons => simp [drawWeight]
        rw [eqset]
        simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
          ← List.append_assoc]
        unfold prior
        iframe
        ipureintro
        refine ⟨by word,by rw [List.length_append]; simp only [List.length_singleton]; word,?_⟩
        intro y hy
        simp only [List.mem_append,List.mem_singleton] at hy
        rcases hy with h | rfl
        · exact good y h
        exact ⟨full,z,small⟩
      case' neg =>
        rw [decide_eq_false small]
        wp_auto
        have bad : ¬goodDraw (x :: xs) := fun h => small h.2
    all_goals
      wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
      wp_for_post
      iapply HΦ
      iframe
      iunfold batchOutcome
      iright
      iexists rs
      simp only [reduceCtorEq,ite_false]
      isplitr
      · ipureintro; exact ⟨len,hrows⟩
      iexists draws
      rw [ite_eq_right (Nat.ne_of_lt room)]
      isplitr
      · ipureintro; exact good
      isplitr
      · ipureintro; exact room
      iexists (x :: xs),interface.nil
      simp only [ite_true]
      iframe result
      iframe
      isplitr
      · ipureintro; exact bad
      iunfold batchErr
      isplitr
      · ipureintro; rfl
      iunfold parseFailure
      iexists e
      iframe
      ipureintro
      exact ⟨rfl,rfl⟩
  have stop : ¬sint.Z j < sint.Z rows.len := by simpa using Hif
  have count : draws.length + 1 = xs.length := by word
  ihave %wlen := ownSlice_len _ _ _ $$ values
  simp only [List.length_cons,List.length_append,List.length_map] at wlen
  have empty : rest = [] := List.length_eq_zero_iff.mp (by word)
  rw [empty,List.append_nil]
  have valid : ∀ r ∈ rs, validRow r := by
    intro r mem
    obtain ⟨idx,hidx,rfl⟩ := List.getElem_of_mem mem
    have ix : idx < xs.length := by omega
    obtain ⟨e,row,he,_,enc⟩ := hrows idx ix _ (List.getElem?_eq_getElem ix)
    rw [List.getElem?_eq_getElem hidx] at he
    obtain rfl := Option.some.inj he
    exact ⟨row,enc⟩
  have widths : ∀ w ∈ unitCoefficient :: draws.map drawWeight, w.arr.length = 66 := by
    intro w mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp mem
    simpa [drawWeight,maskSecret] using (good ys hy).1
  wp_apply wp_checkBatch rows weights rs _ valid widths (by omega)
    $$ [$curve $dest $values] as %ok ⟨-,-,%check⟩
  iapply HΦ
  iframe
  iunfold batchOutcome
  iright
  iexists rs
  simp only [reduceCtorEq,ite_false]
  isplitr
  · ipureintro; exact ⟨len,hrows⟩
  iexists draws
  rw [ite_eq_left count]
  iframe
  ipureintro
  exact ⟨good,trivial,check⟩
end
end Perennial
