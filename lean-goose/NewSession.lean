import BindMessage
import Perennial.Golang.Theory.IfJoin
import NonceGen
import Start
import SessionInit
import SessionOptions
import KeyBytes
import ParseKeys
import Perennial.Proof.io.Link

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr.musig2
open github_com.roasbeef.libp521.internal.curve (SigningGroup PublicNonce field scalar)
open P521 P521.Spec

set_option maxHeartbeats 22000000
set_option maxRecDepth 9000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

-- The context may create another session. There are no message bytes
-- to divide between the context and a preprocessed round.
omit package_sem in
private theorem duplicateEmptyMessage (s : GoSlice) :
    (s ↦* ([] : List w8) : IProp GF) ⊢ s ↦* ([] : List w8) ∗ s ↦* ([] : List w8) := by
  iintro msg
  ihave %len := ownSlice_len _ _ _ $$ msg
  rw [ownSlice_unseal]
  unfold ownSliceDef
  icases msg with (%nil | ⟨data,%cap⟩)
  · isplitr
    all_goals ileft; ipureintro; exact nil
  ihave %nn := typedPointsto_not_null _ _ _ $$ data
  have z : sint.Z s.len = 0 := by simp only [List.length_nil] at len; word
  isplitr
  all_goals
    iright
    isplitr
    · rw [z]
      iapply array_empty _ _ nn
    ipureintro
    exact cap

def selectsSession (f : GoFunc) (set : sessionOptions → sessionOptions) : IProp GF :=
  iprop(□ ∀ (l : Loc) (o : sessionOptions) (Φ : val → IProp GF),
    l ↦ o -∗ ▷ (l ↦ set o -∗ Φ #()) -∗ WP (App (Val #f) (Val #l)) {{ Φ }})

def selectedSession (fs : List (sessionOptions → sessionOptions)) :=
  fs.foldl (fun o f => f o) (zero_val sessionOptions)

def optionMessage (o : sessionOptions) (m : List w8) : IProp GF :=
  if o.msg' = Loc.null then iprop(⌜m = []⌝)
  else iprop(o.msg' ↦{DFrac.discard} array.mk 32 m)

def matchedSigner (c : Context) (ks : List (GoArray w8 66)) (pk : GoArray w8 66) :=
  let d := wideValue c.key'.key'.arr
  d < n ∧ d ≠ 0 ∧ 0 ≤ sint.Z c.index' ∧ ks[(sint.Z c.index').toNat]? = some pk ∧
    Packed (Triple.accumulate d 105) pk true

variable [DecidableEq PublicNonce]

def newRound (c : Context) (ks : List (GoArray w8 66)) (dq : DFrac) (o : sessionOptions)
    (m fresh : List w8) (sp : Spec.Profile) (l : Loc) (err : GoInterface) : IProp GF :=
  let fail := parseFailure l err (go!"nonce generation failed")
  let early := decide (o.msg' = Loc.null)
  let d := c.key'.key'.arr
  iprop((⌜¬∃ pk, matchedSigner c ks pk⌝ ∗ fail) ∨
    ∃ (pk : GoArray w8 66) (bound : GoSlice) (own : PublicNonce) (finish : GoFunc) (ok : Bool),
      let g := {c.group' with message' := bound}
      let fields := [fresh,d,pk.arr,g.list'.arr,g.pk'.arr]
      let k := fun j => if early then Spec.hash sp ("musig/pre/nonce" ++ j) (fields.map transcriptBytes)
        else Spec.hash sp ("musig/nonce" ++ j) ((fields ++ [m]).map transcriptBytes)
      iprop(⌜matchedSigner c ks pk ∧ NonceOutput (k "1") (k "2") own finish ok⌝ ∗
        if ok then
          ∃ (r : Loc) (ns shares : GoSlice), l ↦ Session.mk r ∗
            r ↦ round.mk g c.index' finish ns shares (W64 1) 0 Loc.null ∗
            ns ↦* (List.replicate ks.length (zero_val PublicNonce)).set (sint.Z c.index').toNat own ∗
            shares ↦* List.replicate ks.length (zero_val ShareBytes) ∗ bound ↦* m ∗
            NonceCalls finish sp g c.index' early m pk own ks dq (wideValue d) (k "1") (k "2") ∗
            ⌜err = interface.nil ∧ d.length = 66 ∧ fresh.length = 32⌝
        else fail))

variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]
variable [go.IsStrictlyComparable PublicNonce.ty PublicNonce]

theorem wp_newSession (p : Loc) (c : Context) (opts : GoSlice) (fs : List GoFunc)
    (values : List (sessionOptions → sessionOptions)) (count : fs.length = values.length)
    (o : sessionOptions) (selected : selectedSession values = o) (readerOnly : o.pair' = Loc.null) (m : List w8)
    (ks : List (GoArray w8 66)) (dq : DFrac) (size : c.keys'.len = c.group'.keys'.len)
    (sp : Spec.Profile) (hid : transcriptBytes c.group'.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) c.group'.suite'.expand' sp.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) c.group'.suite'.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (Pre : List w8 → Nat → Prop) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (start : List w8)
    (eof : GoInterface) (unexpected : GoInterfaceOk)
    (allowed : ∀ ys : List w8, ys.length < 32 → Pre (start ++ ys) (32 - ys.length)) :
    {{ musigReady (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗
      isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      p ↦ c ∗ c.group'.keys' ↦*{dq} ks ∗ c.group'.message' ↦* ([] : List w8) ∗
      opts ↦* fs ∗ ([∗list] pair ∈ fs.zip values, selectsSession pair.1 pair.2) ∗
      optionMessage o m ∗
      (match o.r' with | .nil => True | .ok reader => io.readerOk reader Pre S E) ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ (interface.ok unexpected) ∗
      S start }}
      (App (Val (p @!! go.GoType.PointerType Context.ty @!! go!"NewSession")) (Val #opts))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      p ↦ c ∗ c.group'.keys' ↦*{dq} ks ∗ opts ↦* fs ∗ c.group'.message' ↦* ([] : List w8) ∗
      if o.r' = interface.nil then S start ∗ parseFailure l err (go!"nonce reader required")
      else ∃ (ys : List w8) (readErr : GoInterface),
        S (start ++ ys) ∗ io.readFullRes E eof (interface.ok unexpected) start ys 32 readErr ∗
        if readErr = interface.nil then newRound c ks dq o m ys sp l err
        else ⌜l = Loc.null ∧ err = readErr⌝ }} := by
  wp_start as ⟨#ready,#keyPkg,#atomic,#ioPkg,ctx,roster,empty,options,calls,provided,reader,
    #eof,#unexpected,state⟩
  iunfold musigReady at ready
  icases ready with ⟨#pkg,#curve⟩
  ihave %dims := ownSlice_len _ _ _ $$ options
  wp_auto
  -- After j calls the options contain the fold of the first j setters.
  -- A later option may replace the reader or the message.
  ihave HI : iprop(∃ (j : w64) (prev : GoFunc),
    "i" ∷ i_ptr ↦ j ∗ "opt" ∷ opt_ptr ↦ prev ∗
    "o" ∷ o_ptr ↦ selectedSession (values.take (sint.nat j)) ∗
    "%range" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (fs.length : Int)⌝) $$ [i opt o]
  · iexists (W64 0),_
    rw [show selectedSession (values.take (sint.nat (W64 0))) =
      zero_val sessionOptions by rfl]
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
    wp_apply wp_load_slice_index opts _ fs (DFrac.own 1) f range.1 $$ [options] as options
    · iframe; ipureintro; exact hf
    icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hz).1 $$ calls with ⟨call,restore⟩
    iunfold selectsSession at call
    icases call with #call
    wp_bind (App (Val #f) _)
    iapply call $$ o
    imodintro
    iintro o
    ihave proof : (selectsSession (GF := GF) f a) $$ []
    · iunfold selectsSession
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
    simp only [selectedSession,Option.toList_some,List.foldl_append,List.foldl_cons,List.foldl_nil]
    iframe
    ipureintro
    word
  have done : sint.nat j = values.length := by word
  rw [done,List.take_length]
  rw [selected]
  iStructNamed o
  rw [readerOnly]
  cases hr : o.r' with
  | nil =>
    wp_auto
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
    iapply HΦ
    simp only [ite_true]
    iframe
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  | ok src =>
    icases reader with #read
    wp_auto
    ihave %nn := typedPointsto_not_null _ _ _ $$ ctx
    iStructNamed ctx
    icases duplicateEmptyMessage _ $$ empty with ⟨saved,empty⟩
    wp_if_join (fun ret => (iprop(⌜ret = executeVal⌝ ∗
        o_ptr.[sessionOptions, go!"msg"] ↦ o.msg' ∗
        ∃ bound : GoSlice, g_ptr ↦ {c.group' with message' := bound} ∗ bound ↦* m) : IProp GF))
      with [g msg empty provided]
    · iunfold optionMessage at provided
      simp only [ite_eq_left Hif]
      icases provided with %hm
      rw [hm]
      iframe msg
      iexists c.group'.message'
      iframe
    · iunfold optionMessage at provided
      simp only [ite_eq_right Hif]
      ihave input : (slice.mk o.msg' (W64 32) (W64 32) ↦*{DFrac.discard} m : IProp GF) $$ [provided]
      · ihave %ml := array_len _ _ _ _ $$ provided
        rw [ownSlice_unseal]
        unfold ownSliceDef
        iright
        rw [show sint.Z (W64 32) = 32 by rfl]
        iframe
        ipureintro
        omega
      wp_method_call
      wp_auto
      rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 32 - W64 0 = W64 32 by rfl]
      wp_apply wp_bind_message c.group' _ m DFrac.discard $$ [input] as %out ⟨-,copy,-⟩
      · iunfold curveReady at curve
        icases curve with ⟨pkgC,_⟩
        iframe
      iframe msg
      isplitr
      · ipureintro; rfl
      iexists out
      iframe
    iintro %ret ⟨%he,msg,%bound,g,boundMsg⟩
    subst ret
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_private_bytes c.key' as %b ⟨secret,%blen⟩
    ihave %bs := ownSlice_len _ _ _ $$ secret
    have kl : c.key'.key'.arr.length = 66 := by word
    wp_apply convert66 b _ (DFrac.own 1) kl $$ secret as -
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
      simp only [reduceCtorEq,ite_false]
      iframe roster options saved
      isplitl [key keys index group]
      · iapply typedPointsto_combine _ _ _ nn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iexists ys, interface.ok failure
      simp only [reduceCtorEq,ite_false]
      iframe result
      iframe
      ipureintro; simp

    -- ReadFull can return nil only after filling the entire buffer.
    -- Every transcript below therefore receives all 32 bytes.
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
    rw [ownSlice_unseal]
    iunfold ownSliceDef at buf
    icases buf with (%bad | ⟨bytes,-⟩)
    · have h := congrArg (fun x : GoSlice => x.len) bad.1
      exact False.elim ((by decide : W64 32 ≠ W64 0) h)
    rw [show sint.Z (W64 32) = 32 by rfl,show zeros.drop ys.length = [] by simp [zeros,full],
        List.append_nil]
    rw [← ownSlice_unseal]
    wp_auto
    wp_method_call
    wp_auto
    -- The omitted message selects the preprocessing domain. A bound
    -- session hashes the copied message along with the other fields.
    let groupVal := {c.group' with message' := bound}
    let early := decide (o.msg' = Loc.null)
    by_cases valid : ∃ pk, matchedSigner c ks pk
    case neg =>
      have bad : wideValue c.key'.key'.arr < Spec.n → wideValue c.key'.key'.arr ≠ 0 →
          0 ≤ sint.Z c.index' → ∀ pk, ks[(sint.Z c.index').toNat]? = some pk →
          ¬Packed (Triple.accumulate (wideValue c.key'.key'.arr) 105) pk true :=
        fun h z lo pk slot eq => valid ⟨pk,h,z,lo,slot,eq⟩
      wp_apply wp_start_rejected groupVal c.index' _ _ early kl ks dq bad convert66
        $$ [$curve $roster] as roster
      wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
      iapply HΦ
      simp only [reduceCtorEq,ite_false]
      iframe roster options saved
      isplitl [key keys index group]
      · iapply typedPointsto_combine _ _ _ nn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iexists ys,interface.nil
      iframe state result
      simp only [ite_true]
      iunfold newRound
      ileft
      isplitr
      · ipureintro; exact valid
      iunfold parseFailure
      iexists e
      iframe
      ipureintro; exact ⟨rfl,rfl⟩
    obtain ⟨pk,matched⟩ := valid
    obtain ⟨small,nz,lo,slot,eq⟩ := matched
    wp_apply wp_start_nonces groupVal c.index' _ _ early kl ks dq m small nz lo pk slot eq
      sp hid primitive expand32 convert32 convert66 $$ [$curve $atomic $roster $boundMsg]
      as %own %finish %ok ⟨roster,boundMsg,%out,callback⟩
    cases ok
    · wp_auto
      wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
      iapply HΦ
      simp only [reduceCtorEq,ite_false]
      iframe roster options saved
      isplitl [key keys index group]
      · iapply typedPointsto_combine _ _ _ nn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      iexists ys,interface.nil
      iframe state result
      simp only [ite_true]
      iunfold newRound
      iright
      iexists pk,bound,own,finish,false
      isplitr
      · ipureintro; exact ⟨⟨small,nz,lo,slot,eq⟩,out⟩
      simp only [reduceCtorEq,ite_false]
      iunfold parseFailure
      iexists e
      iframe
      ipureintro; exact ⟨rfl,rfl⟩
    wp_auto
    -- Start checked the local slot against the group roster. Go sizes
    -- both new slices from the context roster, so we need equal lengths.
    ihave %dim := ownSlice_len _ _ _ $$ roster
    have length : sint.nat c.keys'.len = ks.length := by rw [size]; exact dim.1.symm
    wp_apply wp_slice_make2 (V := PublicNonce) c.keys'.len $$ [] as %ns ⟨pairs,-⟩
    · ipureintro; rw [size]; exact dim.2
    wp_apply wp_slice_make2 (V := ShareBytes) c.keys'.len $$ [] as %ss ⟨shares,-⟩
    · ipureintro; rw [size]; exact dim.2
    rw [length]
    have lt := (List.getElem?_eq_some_iff.mp slot).choose
    ihave %nd := ownSlice_len _ _ _ $$ pairs
    simp only [List.length_replicate] at nd
    rw [ite_eq_left (show 0 ≤ sint.Z c.index' ∧ sint.Z c.index' < sint.Z ns.len by word)]
    wp_apply wp_store_slice_index ns _ _ own $$ [pairs] as pairs
    · iframe
      ipureintro
      simp only [List.length_replicate]
      omega
    let roundPtr := «$r0_ptr»
    wp_auto
    iapply HΦ
    simp only [reduceCtorEq,ite_false]
    iframe roster options saved
    isplitl [key keys index group]
    · iapply typedPointsto_combine _ _ _ nn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iexists ys,interface.nil
    iframe state result
    simp only [ite_true]
    iunfold newRound
    iright
    iexists pk,bound,own,finish,true
    isplitr
    · ipureintro; exact ⟨⟨small,nz,lo,slot,eq⟩,out⟩
    simp only [ite_true]
    iexists roundPtr,ns,ss
    iframe
    ipureintro
    exact ⟨trivial,kl,full⟩

end
end Perennial
