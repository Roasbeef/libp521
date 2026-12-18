import SignWire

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

-- Record the bytes reachable through the returned pointer. A missing
-- candidate and a discarded candidate both return the signing error.
theorem wp_public_sign_trace (l : Loc) (key : PrivateKey) (msg opts : GoSlice)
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
      ∃ out, ⌜Spec.Triple.signTrace Spec.shake (wideValue key.key'.arr)
        (transcriptBytes m) (transcriptBytes (selectedAux values).arr) out⌝ ∗
      match out with
      | some bytes => ∃ sig : GoArray w8 132, p ↦ Signature.mk sig ∗
          ⌜err = interface.nil ∧ transcriptBytes sig.arr = bytes⌝
      | none => parseFailure p err (go!"unable to sign message") }} := by
  wp_start_folded as ⟨#ready,priv,message,options,calls⟩
  wp_apply wp_sign_public l key msg opts m fs values dq count expand66 expand32 convert32 convert66
    $$ [$ready $priv $message $options $calls]
    as %p %err ⟨priv,message,options,%sig,%ok,%result,rest⟩
  iapply HΦ
  iframe
  have trace := signResult_trace _ _ _ _ _ _ result
  cases ok
  · iexists none
    isplit
    · ipureintro
      exact trace
    simp only [Bool.false_eq_true,ite_false]
    iexact rest
  iexists (some (transcriptBytes sig.arr))
  isplit
  · ipureintro
    exact trace
  simp only [ite_true]
  icases rest with ⟨ptr,%success⟩
  iexists sig
  iframe
  ipureintro
  exact ⟨success,rfl⟩

-- The zero tag denotes the Go zero value. For a live key, both the lift
-- and challenge use the original parity bit.
theorem wp_public_accepts (l s : Loc) (tag : w8) (pk sig : List w8)
    (hp : pk.length = 66) (len : sig.length = 132) (msg : GoSlice) (m : List w8)
    (expand32 : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ schnorrReady (GF := GF) ∗ l ↦ PublicKey.mk (array.mk 67 (tag :: pk)) ∗
      s ↦ Signature.mk (array.mk 132 sig) ∗ msg ↦* m }}
      (App (App (Val (s @!! go.GoType.PointerType Signature.ty @!! go!"Verify"))
        (Val #msg)) (Val #l))
    {{ (ok : Bool), RET #ok;
      l ↦ PublicKey.mk (array.mk 67 (tag :: pk)) ∗ s ↦ Signature.mk (array.mk 132 sig) ∗
      msg ↦* m ∗ ⌜ok = true ↔ tag ≠ W8 0 ∧
        Spec.Triple.accepts Spec.shake (transcriptBytes (packedSEC (tag :: pk))) (transcriptBytes m)
          (transcriptBytes (sig.take 66)) (transcriptBytes (sig.drop 66))⌝ }} := by
  wp_start_folded as ⟨#ready,key,signature,message⟩
  wp_apply wp_public_verify l s tag pk sig hp len msg m expand32 convert32 convert66
    $$ [$ready $key $signature $message] as ⟨key,signature,message⟩
  iapply HΦ
  iframe
  ipureintro
  exact public_verify_iff tag pk m sig

end
end Perennial
