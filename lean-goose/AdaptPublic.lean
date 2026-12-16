import Extract
import Adapt
import VerifyPublic
import ParseKeys
import ScalarBytes

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open github_com.roasbeef.libp521.schnorr
open P521 P521.Spec

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

private theorem zero_accumulate (i : Nat) : Triple.accumulate 0 i = ⟨0,1,0⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have carry : Triple.carryIn 0 i = 0 := by
      cases i <;> simp [Triple.carryIn,signBit]
    simp only [Triple.accumulate,ih,Nat.zero_div,carry]
    rw [show magnitude 0 0 = 0 by rfl,show signBit 0 = 0 by rfl,
      Triple.signedRow,ite_eq_left rfl,Triple.row,ite_eq_left rfl]
    rfl

private theorem nonce_finite (q : Triple) (t : List w8)
    (h : nonceMatches q t = true) : q.z ≠ 0 := by
  unfold nonceMatches at h
  exact (of_decide_eq_true h).1

-- A successful curve.Extract cannot fail the public private-key parser.
-- Its scalar is reduced modulo n and its multiple of G is finite.
private theorem extract_canonical {pre sig t : List w8} {out : GoArray w8 66}
    (h : extractResult pre sig t out true) :
    wideValue out.arr ≠ 0 ∧ wideValue out.arr < n := by
  dsimp only [extractResult] at h
  split at h
  case isFalse => exact False.elim ((by decide : true ≠ false) h.1)
  rename_i good
  let k := (wideValue (sig.drop 66) + n - wideValue (pre.drop 66)) % n
  have small : k < n := Nat.mod_lt _ (by decide)
  have nz : k ≠ 0 := by
    have finite := nonce_finite (Triple.accumulate k 105) t good.2.2.2.2
    intro eq
    rw [eq,zero_accumulate] at finite
    exact finite rfl
  have value : wideValue out.arr = k := by
    change num (transcriptBytes out.arr) = k
    rw [h.2]
    exact Triple.num_be 66 k (Nat.lt_trans small (by decide))
  rw [value]
  exact ⟨nz,small⟩

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

theorem wp_adapt_missing (p k : Loc) (missing : p = Loc.null ∨ k = Loc.null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (p @!! go.GoType.PointerType PreSignature.ty @!! go!"Adapt")) (Val #k))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      parseFailure l err (go!"missing pre-signature or adaptor secret") }} := by
  wp_start
  wp_auto
  by_cases hp : p = Loc.null
  · rw [decide_eq_true hp]
    wp_auto
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  rw [decide_eq_false hp]
  wp_auto
  rw [decide_eq_true (missing.resolve_left hp)]
  wp_auto
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

theorem wp_adapt_public (p k : Loc) (pre : List w8) (key : PrivateKey)
    (len : pre.length = 132) (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable internal.curve.scalar.ty internal.curve.scalar] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗
      p ↦ PreSignature.mk (array.mk 132 pre) ∗ k ↦ key }}
      (App (Val (p @!! go.GoType.PointerType PreSignature.ty @!! go!"Adapt")) (Val #k))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      p ↦ PreSignature.mk (array.mk 132 pre) ∗ k ↦ key ∗
      ∃ out ok, ⌜adaptResult pre key.key'.arr out ok⌝ ∗
      if ok then l ↦ Signature.mk out ∗ ⌜err = interface.nil⌝
      else parseFailure l err (go!"unable to adapt pre-signature") }} := by
  wp_start as ⟨presig,priv⟩
  ihave %hp := typedPointsto_not_null _ _ _ $$ presig
  ihave %hk := typedPointsto_not_null _ _ _ $$ priv
  wp_auto
  rw [decide_eq_false hp]
  wp_auto
  rw [decide_eq_false hk]
  wp_auto
  iStructNamed presig
  wp_method_call
  wp_auto
  wp_apply wp_private_bytes key as %raw ⟨bytes,%dims⟩
  ihave %size := ownSlice_len _ _ _ $$ bytes
  have width : key.key'.arr.length = 66 := by word
  wp_apply convert66 raw _ (DFrac.own 1) width $$ bytes as -
  wp_apply wp_adapt pre key.key'.arr len width convert66 as %out %ok %result
  ihave presig : (p ↦ PreSignature.mk (array.mk 132 pre) : IProp GF) $$ [data]
  · iapply typedPointsto_combine _ _ _ hp
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  cases ok <;> wp_auto
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    iframe presig priv
    iexists out,false
    simp only [Bool.false_eq_true,ite_false]
    isplitr
    · ipureintro; exact result
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  iapply HΦ
  iframe presig priv
  iexists out,true
  simp only [ite_true]
  iframe
  ipureintro
  exact result

-- SerializePacked runs before either signature pointer is inspected.
theorem wp_extract_nil_adaptor (p s : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (App (Val (p @!! go.GoType.PointerType PreSignature.ty @!! go!"Extract"))
        (Val #s)) (Val #Loc.null))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      parseFailure l err (go!"missing extraction input") }} := by
  wp_start
  wp_auto
  wp_apply wp_serialize_packed_nil
  wp_if_destruct
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  wp_if_destruct <;>
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩ <;>
    iapply HΦ <;> iunfold parseFailure <;> iexists e <;> iframe <;> ipureintro <;> exact ⟨rfl,rfl⟩

theorem wp_extract_missing (p s a : Loc) (adaptor : PublicKey)
    (missing : p = Loc.null ∨ s = Loc.null) (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗ a ↦ adaptor }}
      (App (App (Val (p @!! go.GoType.PointerType PreSignature.ty @!! go!"Extract"))
        (Val #s)) (Val #a))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      a ↦ adaptor ∗ parseFailure l err (go!"missing extraction input") }} := by
  wp_start as key
  wp_auto
  wp_apply wp_serialize_packed a adaptor (DFrac.own 1) convert66 $$ [$key] as %x ⟨key,_⟩
  by_cases hp : p = Loc.null
  · rw [decide_eq_true hp]
    wp_auto
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    iframe key
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  rw [decide_eq_false hp]
  wp_auto
  rw [decide_eq_true (missing.resolve_left hp)]
  wp_auto
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iframe key
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

theorem wp_extract_public (p s a : Loc) (tag : w8) (pk pre sig : List w8)
    (hp : pk.length = 66) (lp : pre.length = 132) (ls : sig.length = 132)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ schnorrReady (GF := GF) ∗ a ↦ PublicKey.mk (array.mk 67 (tag :: pk)) ∗
      p ↦ PreSignature.mk (array.mk 132 pre) ∗ s ↦ Signature.mk (array.mk 132 sig) }}
      (App (App (Val (p @!! go.GoType.PointerType PreSignature.ty @!! go!"Extract"))
        (Val #s)) (Val #a))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err);
      a ↦ PublicKey.mk (array.mk 67 (tag :: pk)) ∗
      p ↦ PreSignature.mk (array.mk 132 pre) ∗ s ↦ Signature.mk (array.mk 132 sig) ∗
      if tag = W8 0 then parseFailure l err (go!"missing extraction input")
      else ∃ out ok, ⌜extractResult pre sig (packedSEC (tag :: pk)) out ok⌝ ∗
        if ok then l ↦ PrivateKey.mk out ∗ ⌜err = interface.nil⌝
        else parseFailure l err (go!"signature does not reveal the adaptor secret") }} := by
  wp_start as ⟨#ready,key,presig,signature⟩
  iunfold schnorrReady at ready
  icases ready with ⟨#pkg,#curve⟩
  ihave %pn := typedPointsto_not_null _ _ _ $$ presig
  ihave %sn := typedPointsto_not_null _ _ _ $$ signature
  wp_auto
  wp_apply wp_serialize_packed a _ (DFrac.own 1) convert66 $$ [$key] as %x ⟨key,result⟩
  rw [decide_eq_false pn]
  wp_auto
  rw [decide_eq_false sn]
  simp only [List.getElem?_cons_zero,Option.some.injEq]
  split
  · icases result with %h
    rw [h]
    wp_auto
    wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    iframe key presig signature
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  icases result with ⟨bytes,%dims⟩
  wp_auto
  have nonnil : x ≠ slice.nil := by
    intro eq
    rw [eq] at dims
    exact (by decide : W64 0 ≠ W64 66) dims.1
  rw [decide_eq_false nonnil]
  wp_auto
  iStructNamed presig
  irename data => pdata
  iStructNamed signature
  have width := packedSEC_len tag pk hp
  wp_apply convert66 _ _ (DFrac.own 1) width $$ bytes as -
  wp_apply wp_Extract pre sig _ lp ls width convert66 $$ curve as %out %ok %checked
  ihave presig : (p ↦ PreSignature.mk (array.mk 132 pre) : IProp GF) $$ [pdata]
  · iapply typedPointsto_combine _ _ _ pn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave signature : (s ↦ Signature.mk (array.mk 132 sig) : IProp GF) $$ [data]
  · iapply typedPointsto_combine _ _ _ sn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  cases ok <;> wp_auto
  · wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
    iapply HΦ
    iframe key presig signature
    iexists out,false
    simp only [Bool.false_eq_true,ite_false]
    isplitr
    · ipureintro; exact checked
    iunfold parseFailure
    iexists e
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  ihave %len := array_len _ _ _ _ $$ secret
  ihave raw := owned_bytes secret_ptr 66 out (by decide) $$ secret
  rw [show sint.Z (W64 0) = 0 from rfl,go.arrayIndexRef_0,
    show W64 66 - W64 0 = W64 66 from rfl]
  wp_apply wp_parsePrivate _ out.arr (DFrac.own 1) (by omega) convert66 $$ [$raw]
    as %l %err ⟨_,parsed⟩
  rw [ite_eq_left (extract_canonical checked)]
  iapply HΦ
  iframe key presig signature
  iexists out,true
  simp only [ite_true]
  isplitr
  · ipureintro; exact checked
  iexact parsed

end
end Perennial
