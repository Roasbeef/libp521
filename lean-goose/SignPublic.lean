import Sign
import VerifyPublic
import CustomNonce
import ParseKeys

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr
open P521

set_option maxHeartbeats 7000000
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

theorem wp_sign_nil_key (msg opts : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (App (App (Val (@! Sign)) (Val #Loc.null)) (Val #msg)) (Val #opts))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      parseFailure p err (go!"missing private key") }} := by
  wp_start
  wp_auto
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

def selectedAux (xs : List (GoArray w8 32)) :=
  xs.getLast?.getD (zero_val (GoArray w8 32))

-- CustomNonce proves this persistent option contract.
def setsAux (f : GoFunc) (aux : GoArray w8 32) : IProp GF :=
  iprop(□ ∀ (l : Loc) (o : signOptions) (Φ : val → IProp GF),
    l ↦ o -∗ ▷ (l ↦ signOptions.mk aux -∗ Φ #()) -∗
      WP (App (Val #f) (Val #l)) {{ Φ }})

theorem wp_sign_public (l : Loc) (key : PrivateKey) (msg opts : GoSlice)
    (m : List w8) (fs : List GoFunc) (values : List (GoArray w8 32)) (dq : DFrac)
    (count : fs.length = values.length)
    (expand66 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable internal.curve.scalar.ty internal.curve.scalar]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ schnorrReady (GF := GF) ∗ l ↦ key ∗ msg ↦* m ∗ opts ↦*{dq} fs ∗
      ([∗list] pair ∈ fs.zip values, setsAux pair.1 pair.2) }}
      (App (App (App (Val (@! Sign)) (Val #l)) (Val #msg)) (Val #opts))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      l ↦ key ∗ msg ↦* m ∗ opts ↦*{dq} fs ∗
      ∃ sig ok, ⌜signResult Spec.shake key.key'.arr m (selectedAux values).arr sig ok⌝ ∗
      if ok then p ↦ Signature.mk sig ∗ ⌜err = interface.nil⌝
      else parseFailure p err (go!"unable to sign message") }} := by
  wp_start as ⟨#ready,priv,message,options,calls⟩
  iunfold schnorrReady at ready
  icases ready with ⟨#pkg,#curve⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ priv
  ihave %dims := ownSlice_len _ _ _ $$ options
  wp_auto
  rw [decide_eq_false hl]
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
  wp_apply wp_shakeProfile
  wp_apply wp_profile_sign (internal.curve.Profile.mk (go!"SHAKE256")
    (functions crypto.sha3.SumSHAKE256 [])) Spec.shake key.key'.arr (selectedAux values).arr
    kl (by omega) msg m rfl expand66 expand32 convert32 convert66
    $$ [$curve $message] as %sig %ok ⟨message,%signed⟩
  cases ok <;> wp_auto
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    iframe priv message options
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
  iframe priv message options
  iexists sig,true
  simp only [ite_true]
  iframe
  ipureintro
  exact signed

end
end Perennial
