import AdaptVerified
import VerifyPublic
import ParseKeys

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr
open P521

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

-- A nil argument needs no resource. The public keys can alias when
-- the caller splits the read permission between them.
def completionRead {V : Type} [TypedPointsto (GF := GF) V] (p : Loc) (v : V) (dq : DFrac) :
    IProp GF :=
  iprop(if p = Loc.null then True else p ↦{dq} v)

abbrev completionKeyMissing (p : Loc) (k : PublicKey) :=
  p = Loc.null ∨ k.key'.arr[0]? = some (W8 0)

private def completionBytes (p : Loc) (k : PublicKey) (s : GoSlice) : IProp GF :=
  iprop(if completionKeyMissing p k then ⌜s = slice.nil⌝
    else s ↦* packedSEC k.key'.arr ∗ ⌜s.len = W64 66 ∧ s.cap = W64 66⌝)

private theorem wp_completion_packed (l : Loc) (k : PublicKey) (dq : DFrac)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗ completionRead l k dq }}
      (App (Val (l @!! go.GoType.PointerType PublicKey.ty @!! go!"SerializePacked")) (Val #()))
    {{ (out : GoSlice), RET #out; completionRead l k dq ∗ completionBytes l k out }} := by
  wp_start_folded as pub
  iunfold completionRead at pub
  by_cases nil : l = Loc.null
  · subst l
    wp_apply wp_serialize_packed_nil
    iapply HΦ
    iunfold completionRead
    iunfold completionBytes
    simp only [completionKeyMissing,_root_.true_or,ite_true]
    ipureintro
    exact ⟨True.intro,True.intro⟩
  rw [ite_eq_right nil]
  wp_apply wp_serialize_packed l k dq convert66 $$ [$pub] as %out ⟨pub,bytes⟩
  iapply HΦ
  iunfold completionRead
  iunfold completionBytes
  simp only [completionKeyMissing,nil,_root_.false_or,ite_false]
  iframe

private theorem wp_completion_pub (l : Loc) (k : PublicKey) (dq : DFrac)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗ completionRead l k dq }}
      (App (Val (@! SerializePubKey)) (Val #l))
    {{ (out : GoSlice), RET #out; completionRead l k dq ∗ completionBytes l k out }} := by
  wp_start as pub
  wp_auto
  wp_apply wp_completion_packed l k dq convert66 $$ [$pub] as %out ⟨pub,bytes⟩
  iapply HΦ
  iframe

-- Both serializers run before the nil checks. A zero SEC tag denotes
-- a missing key, while a present key may pack to 66 zero bytes.
theorem wp_public_adaptVerified (p sk pk t : Loc) (pre : PreSignature) (secret : PrivateKey)
    (pub adaptor : PublicKey) (dp ds dk dt : DFrac) (msg : GoSlice) (m : List w8)
    (expand32 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable internal.curve.scalar.ty internal.curve.scalar]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ schnorrReady (GF := GF) ∗ completionRead p pre dp ∗ completionRead sk secret ds ∗
       completionRead pk pub dk ∗ completionRead t adaptor dt ∗ msg ↦* m }}
      (App (App (App (App
        (Val (p @!! go.GoType.PointerType PreSignature.ty @!! go!"AdaptVerified"))
        (Val #sk)) (Val #msg)) (Val #pk)) (Val #t))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
       completionRead p pre dp ∗ completionRead sk secret ds ∗
       completionRead pk pub dk ∗ completionRead t adaptor dt ∗ msg ↦* m ∗
       if p = Loc.null ∨ sk = Loc.null ∨ completionKeyMissing pk pub ∨ completionKeyMissing t adaptor then
         parseFailure l err (go!"missing completion input")
       else ∃ sig ok, ⌜checkedAdaptResult Spec.shake (packedSEC pub.key'.arr) m
           (packedSEC adaptor.key'.arr) pre.data'.arr secret.key'.arr sig ok⌝ ∗
         if ok then l ↦ Signature.mk sig ∗ ⌜err = interface.nil⌝
         else parseFailure l err (go!"completed signature does not verify") }} := by
  wp_start as ⟨#ready,input,priv,key,point,message⟩
  iunfold schnorrReady at ready
  icases ready with ⟨#pkg,#curve⟩
  wp_auto
  wp_apply wp_completion_packed t adaptor dt convert66 $$ [$point] as %a ⟨point,ab⟩
  wp_apply wp_completion_pub pk pub dk convert66 $$ [$key] as %x ⟨key,xb⟩
  have present (s : GoSlice) (len : s.len = W64 66) : s ≠ slice.nil := by
    intro eq
    rw [eq] at len
    contradiction
  by_cases np : p = Loc.null
  case' pos =>
    rw [decide_eq_true np]
    simp only [np,_root_.true_or,ite_true]
    wp_auto
  case' neg =>
    rw [decide_eq_false np]
    wp_auto
    by_cases ns : sk = Loc.null
    case' pos =>
      rw [decide_eq_true ns]
      simp only [ns,_root_.true_or,_root_.or_true,ite_true]
      wp_auto
    case' neg =>
      rw [decide_eq_false ns]
      wp_auto
      iunfold completionBytes at xb
      by_cases nk : completionKeyMissing pk pub
      case' pos =>
        rw [ite_eq_left nk]
        simp only [nk,_root_.true_or,_root_.or_true,ite_true]
        icases xb with %nil
        subst x
        wp_auto
      case' neg =>
        rw [ite_eq_right nk]
        icases xb with ⟨xb,%xd⟩
        have xn := present x xd.1
        rw [decide_eq_false xn]
        wp_auto
        iunfold completionBytes at ab
        by_cases nt : completionKeyMissing t adaptor
        case' pos =>
          rw [ite_eq_left nt]
          simp only [nt,_root_.or_true,ite_true]
          icases ab with %nil
          subst a
          wp_auto
        case neg =>
          rw [ite_eq_right nt]
          icases ab with ⟨ab,%ad⟩
          have an := present a ad.1
          rw [decide_eq_false an]
          wp_auto
          simp only [np,ns,nk,nt,_root_.false_or,ite_false]
          iunfold completionRead at input
          iunfold completionRead at priv
          rw [ite_eq_right np,ite_eq_right ns]
          iStructNamed input
          ihave %len := array_len _ _ _ _ $$ data
          change (132 : Int) = ↑pre.data'.arr.length at len
          ihave %xl := ownSlice_len _ _ _ $$ xb
          ihave %al := ownSlice_len _ _ _ $$ ab
          have hp : (packedSEC pub.key'.arr).length = 66 := by word
          have ha : (packedSEC adaptor.key'.arr).length = 66 := by word
          wp_apply convert66 _ _ (DFrac.own 1) hp $$ xb as -
          wp_apply convert66 _ _ (DFrac.own 1) ha $$ ab as -
          wp_method_call
          wp_auto
          wp_apply wp_private_bytes secret as %s ⟨raw,%sd⟩
          ihave %sl := ownSlice_len _ _ _ $$ raw
          have hs : secret.key'.arr.length = 66 := by word
          wp_apply convert66 _ _ (DFrac.own 1) hs $$ raw as -
          wp_apply wp_shakeProfile
          wp_apply wp_adaptVerified (internal.curve.Profile.mk (go!"SHAKE256")
            (functions crypto.sha3.SumSHAKE256 [])) Spec.shake _ _ pre.data'.arr _
            hp (by omega) hs msg m rfl expand32 convert32 convert66
            $$ [$curve $message] as %sig %ok ⟨message,%checked⟩
          ihave input : (completionRead p pre dp : IProp GF) $$ [data]
          · iunfold completionRead
            rw [ite_eq_right np]
            iapply typedPointsto_combine _ _ _ np
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          ihave priv : (completionRead sk secret ds : IProp GF) $$ [priv]
          · iunfold completionRead
            rw [ite_eq_right ns]
            iexact priv
          cases ok <;> wp_auto
          · wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
            iapply HΦ
            iframe input priv key point message
            iexists sig,false
            simp only [Bool.false_eq_true,ite_false]
            isplitr
            · ipureintro; exact checked
            iunfold parseFailure
            iexists e
            iframe
            ipureintro; exact ⟨rfl,rfl⟩
          iapply HΦ
          iframe input priv key point message
          iexists sig,true
          simp only [ite_true]
          iframe
          ipureintro; exact checked
  all_goals
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,reason⟩
    iapply HΦ
    iframe input priv key point message
    iunfold parseFailure
    iexists e
    iframe
    ipureintro; exact ⟨rfl,rfl⟩

end
end Perennial
