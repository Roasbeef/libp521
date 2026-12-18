import PreSign
import SignPublic
import VerifyPublic

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr
open P521

set_option maxHeartbeats 10000000
set_option maxRecDepth 6500

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

-- A nil argument needs no storage. Fractional shares allow the signer
-- and adaptor to refer to the same public key.
def publicInput (l : Loc) (tag : w8) (bs : List w8) (dq : DFrac) : IProp GF :=
  iprop(if l = Loc.null then True else l ↦{dq} PublicKey.mk (array.mk 67 (tag :: bs)))

theorem wp_publicInput (l : Loc) (tag : w8) (bs : List w8) (dq : DFrac)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗ publicInput l tag bs dq }}
      (App (Val (l @!! go.GoType.PointerType PublicKey.ty @!! go!"SerializePacked")) (Val #()))
    {{ (out : GoSlice), RET #out; publicInput l tag bs dq ∗
      ⌜out = slice.nil ↔ l = Loc.null ∨ tag = W8 0⌝ ∗
      if out = slice.nil then True else out ↦* packedSEC (tag :: bs) }} := by
  wp_start_folded as key
  by_cases nil : l = Loc.null
  · rw [nil]
    wp_apply wp_serialize_packed_nil
    iapply HΦ
    iframe key
    simp only [eq_self,true_or,ite_true]
    isplit
    · ipureintro; trivial
    ipureintro; trivial
  iunfold publicInput at key
  rw [ite_eq_right nil]
  wp_apply wp_serialize_packed l _ dq convert66 $$ [$key] as %out ⟨key,enc⟩
  iapply HΦ
  iunfold publicInput
  simp only [ite_false,List.getElem?_cons_zero,Option.some.injEq,nil,_root_.false_or]
  iframe key
  by_cases missing : tag = W8 0
  · rw [ite_eq_left missing]
    icases enc with %eq
    rw [eq,ite_eq_left rfl]
    isplit
    · ipureintro; exact ⟨fun _ => missing,fun _ => rfl⟩
    ipureintro; trivial
  rw [ite_eq_right missing]
  icases enc with ⟨data,%bounds⟩
  have nz : out ≠ slice.nil := by
    intro eq
    rw [eq] at bounds
    exact (by decide : W64 0 ≠ W64 66) bounds.1
  rw [ite_eq_right nz]
  iframe data
  ipureintro
  exact iff_of_false nz missing

theorem wp_publicInput_x (l : Loc) (tag : w8) (bs : List w8) (dq : DFrac)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗ publicInput l tag bs dq }}
      (App (Val (@! SerializePubKey)) (Val #l))
    {{ (out : GoSlice), RET #out; publicInput l tag bs dq ∗
      ⌜out = slice.nil ↔ l = Loc.null ∨ tag = W8 0⌝ ∗
      if out = slice.nil then True else out ↦* packedSEC (tag :: bs) }} := by
  wp_start as key
  wp_auto
  wp_apply wp_publicInput l tag bs dq convert66 $$ [$key] as %out ⟨key,%h,data⟩
  iapply HΦ
  iframe
  ipureintro
  exact h

-- Both serializers run before the receiver check. A nil receiver,
-- a nil key or a key with a zero SEC tag makes verification fail.
theorem wp_public_preVerify (l t s : Loc) (tag ttag : w8) (pk tp pre : List w8)
    (dq tq : DFrac) (hp : pk.length = 66) (ht : tp.length = 66)
    (len : pre.length = 132) (msg : GoSlice) (m : List w8)
    (expand32 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field] :
    {{ schnorrReady (GF := GF) ∗ publicInput l tag pk dq ∗ publicInput t ttag tp tq ∗
      (if s = Loc.null then True else s ↦ PreSignature.mk (array.mk 132 pre)) ∗ msg ↦* m }}
      (App (App (App (Val (s @!! go.GoType.PointerType PreSignature.ty @!! go!"Verify"))
        (Val #msg)) (Val #l)) (Val #t))
    {{ RET #(if s = Loc.null ∨ (l = Loc.null ∨ tag = W8 0) ∨ (t = Loc.null ∨ ttag = W8 0)
        then false else preVerifyTriple Spec.shake (packedSEC (tag :: pk)) m (packedSEC (ttag :: tp)) pre);
      publicInput l tag pk dq ∗ publicInput t ttag tp tq ∗
      (if s = Loc.null then True else s ↦ PreSignature.mk (array.mk 132 pre)) ∗ msg ↦* m }} := by
  wp_start as ⟨#ready,key,adpt,signature,message⟩
  iunfold schnorrReady at ready
  icases ready with ⟨#pkg,#curve⟩
  wp_auto
  wp_apply wp_publicInput t ttag tp tq convert66 $$ [$adpt] as %packed ⟨adpt,%missingT,encT⟩
  wp_apply wp_publicInput_x l tag pk dq convert66 $$ [$pkg $key] as %x ⟨key,%missingX,encX⟩
  by_cases nil : s = Loc.null
  · rw [decide_eq_true nil,ite_eq_left (Or.inl nil)]
    wp_auto
    iapply HΦ
    iframe
  simp only [decide_eq_false nil,ite_eq_right nil]
  wp_auto
  by_cases nilX : x = slice.nil
  · rw [decide_eq_true nilX,ite_eq_left (Or.inr (Or.inl (missingX.mp nilX)))]
    wp_auto
    iapply HΦ
    iframe
  simp only [decide_eq_false nilX,ite_eq_right nilX]
  wp_auto
  by_cases nilT : packed = slice.nil
  · rw [decide_eq_true nilT,ite_eq_left (Or.inr (Or.inr (missingT.mp nilT)))]
    wp_auto
    iapply HΦ
    iframe
  simp only [decide_eq_false nilT,ite_eq_right nilT]
  wp_auto
  ihave #initialized : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at curve
    icases curve with ⟨init,_⟩
    iexact init
  iStructNamed signature
  have pl := packedSEC_len tag pk hp
  have tl := packedSEC_len ttag tp ht
  wp_apply convert66 _ _ (DFrac.own 1) tl $$ encT as -
  wp_apply convert66 _ _ (DFrac.own 1) pl $$ encX as -
  wp_apply wp_shakeProfile
  wp_apply wp_preVerify (internal.curve.Profile.mk (go!"SHAKE256") (functions crypto.sha3.SumSHAKE256 []))
    Spec.shake (packedSEC (tag :: pk)) (packedSEC (ttag :: tp)) pre pl tl len msg m rfl expand32 convert32 convert66
    $$ [$curve $message] as message
  rw [ite_eq_right (not_or.mpr ⟨nil,not_or.mpr ⟨mt missingX.mpr nilX,mt missingT.mpr nilT⟩⟩)]
  iapply HΦ
  iframe
  iapply typedPointsto_combine _ _ _ nil
  simp only [TypedPointsto.typedPointstoDef]
  iframe

-- The public wrapper checks both pointers before it runs the nonce
-- options. The result carries the bytes stored in the returned object.
theorem wp_public_preSign (l t : Loc) (key : PrivateKey) (tag : w8) (tp : List w8)
    (tq : DFrac) (ht : tp.length = 66) (msg opts : GoSlice)
    (m : List w8) (fs : List GoFunc) (values : List (GoArray w8 32)) (dq : DFrac)
    (count : fs.length = values.length)
    (expand66 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable internal.curve.scalar.ty internal.curve.scalar] :
    {{ schnorrReady (GF := GF) ∗ (if l = Loc.null then True else l ↦ key) ∗
      publicInput t tag tp tq ∗ msg ↦* m ∗ opts ↦*{dq} fs ∗
      ([∗list] pair ∈ fs.zip values, setsAux pair.1 pair.2) }}
      (App (App (App (App (Val (@! PreSign)) (Val #l)) (Val #msg)) (Val #t)) (Val #opts))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      (if l = Loc.null then True else l ↦ key) ∗ publicInput t tag tp tq ∗ msg ↦* m ∗ opts ↦*{dq} fs ∗
      if l = Loc.null ∨ t = Loc.null ∨ tag = W8 0 then
        parseFailure p err (go!"missing private key or adaptor point")
      else ∃ sig ok, ⌜preSignResult Spec.shake key.key'.arr m (selectedAux values).arr
        (packedSEC (tag :: tp)) sig ok⌝ ∗
        if ok then p ↦ PreSignature.mk sig ∗ ⌜err = interface.nil⌝
        else parseFailure p err (go!"unable to pre-sign message") }} := by
  wp_start as ⟨#ready,priv,adpt,message,options,calls⟩
  iunfold schnorrReady at ready
  icases ready with ⟨#pkg,#curve⟩
  ihave %dims := ownSlice_len _ _ _ $$ options
  wp_auto
  wp_apply wp_publicInput t tag tp tq convert66 $$ [$adpt] as %packed ⟨adpt,%missing,enc⟩
  by_cases nil : l = Loc.null
  · rw [decide_eq_true nil]
    wp_auto
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    iframe priv adpt message options
    rw [ite_eq_left (Or.inl nil)]
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  simp only [decide_eq_false nil,ite_eq_right nil]
  wp_auto
  by_cases nilT : packed = slice.nil
  · rw [decide_eq_true nilT]
    wp_auto
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    iframe priv adpt message options
    rw [ite_eq_left (Or.inr (missing.mp nilT))]
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  simp only [decide_eq_false nilT,ite_eq_right nilT,ite_eq_right (not_or.mpr ⟨nil,mt missing.mpr nilT⟩)]
  wp_auto

  -- Each option replaces the previous auxiliary bytes. Without
  -- options, the zero value of signOptions supplies the mask input.
  ihave HI : iprop(∃ (j : w64) (prev : GoFunc),
    "i" ∷ i_ptr ↦ j ∗ "opt" ∷ opt_ptr ↦ prev ∗
    "o" ∷ o_ptr ↦ signOptions.mk (selectedAux (values.take (sint.nat j))) ∗
    "%range" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (fs.length : Int)⌝) $$ [i opt o]
  · iexists (W64 0),_
    rw [show signOptions.mk (selectedAux (values.take (sint.nat (W64 0)))) =
      zero_val signOptions by rfl]
    iframe
    ipureintro
    exact ⟨by word,by word⟩
  wp_for HI
  by_cases Hif : sint.Z j < sint.Z opts.len
  · rw [decide_eq_true Hif,ite_eq_left (by decide)]
    wp_auto
    have lt : sint.nat j < fs.length := by word
    obtain ⟨f,hf⟩ : ∃ f, fs[sint.nat j]? = some f := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨a,ha⟩ : ∃ a, values[sint.nat j]? = some a :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have hz : (fs.zip values)[sint.nat j]? = some (f,a) := by
      simp [List.getElem?_zip_eq_some,hf,ha]
    simp only [ite_eq_left (And.intro range.1 Hif)]
    wp_apply wp_load_slice_index opts _ fs dq f range.1 $$ [options] as options
    · iframe; ipureintro; exact hf
    icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hz).1 $$ calls with ⟨call,restore⟩
    iunfold setsAux at call
    icases call with #call
    wp_bind (App (Val #f) _)
    iapply call $$ o
    imodintro
    iintro o
    ihave proof : (setsAux (GF := GF) f a) $$ []
    · iunfold setsAux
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
    simp only [selectedAux,Option.toList_some,List.getLast?_append,List.getLast?_singleton]
    iframe
    ipureintro
    word
  rw [decide_eq_false Hif,ite_eq_right (by decide),ite_eq_right (by decide)]
  wp_auto
  have done : sint.nat j = values.length := by word
  rw [done,List.take_length]
  iStructNamed o
  ihave %width := array_len _ _ _ _ $$ aux
  change (32 : Int) = ↑(selectedAux values).arr.length at width
  wp_method_call
  wp_auto
  wp_apply wp_private_bytes key as %data ⟨raw,%ds⟩
  ihave %size := ownSlice_len _ _ _ $$ raw
  have kl : key.key'.arr.length = 66 := by word
  wp_apply convert66 data key.key'.arr (DFrac.own 1) kl $$ raw as -
  have tl := packedSEC_len tag tp ht
  wp_apply convert66 _ _ (DFrac.own 1) tl $$ enc as -
  wp_apply wp_shakeProfile
  wp_apply wp_preSign (internal.curve.Profile.mk (go!"SHAKE256")
    (functions crypto.sha3.SumSHAKE256 [])) Spec.shake key.key'.arr (selectedAux values).arr
    (packedSEC (tag :: tp)) kl (by omega) tl msg m rfl expand66 expand32 convert32 convert66
    $$ [$curve $message] as %sig %ok ⟨message,%signed⟩
  cases ok <;> wp_auto
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    iframe priv adpt message options
    iexists sig,false
    simp only [Bool.false_eq_true,ite_false]
    isplitr
    · ipureintro; exact signed
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  iapply HΦ
  iframe priv adpt message options
  iexists sig,true
  simp only [ite_true]
  iframe
  ipureintro
  exact signed

end
end Perennial
