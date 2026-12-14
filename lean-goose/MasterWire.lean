import Master
import HDWire

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.bip32
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.bip32.Assumptions]

-- Retain both possible Go errors alongside the draft result. The
-- seed length is recovered from slice ownership in both branches.
theorem wp_master_trace (seed : GoSlice) (bs : List w8)
    (primitive : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 130))
    (convert64 : SliceArraySpec (GF := GF) 64)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ bip32Ready (GF := GF) ∗ seed ↦* bs }}
      (App (Val (@! NewMaster)) (Val #seed))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); seed ↦* bs ∗
      ((⌜Triple.masterTrace shake (transcriptBytes bs) none⌝ ∗
        (parseFailure l err (go!"seed must contain 32 to 64 bytes") ∨
         parseFailure l err (go!"invalid zero private key"))) ∨
      (∃ (d : GoArray w8 66) (chain : GoArray w8 64),
        ⌜Triple.masterTrace shake (transcriptBytes bs)
          (some (transcriptBytes d.arr,transcriptBytes chain.arr))⌝ ∗
        l ↦ ExtendedKey.mk (array.mk 67 (W8 0 :: d.arr)) chain ∗ ⌜err = interface.nil⌝)) }} := by
  wp_start_folded as ⟨#ready,data⟩
  ihave %size := ownSlice_len _ _ _ $$ data
  have len : (transcriptBytes bs).size = (sint.Z seed.len).toNat := by
    simpa [transcriptBytes] using size.1
  by_cases valid : 32 ≤ sint.Z seed.len ∧ sint.Z seed.len ≤ 64
  · have good : 32 ≤ (transcriptBytes bs).size ∧ (transcriptBytes bs).size ≤ 64 := by omega
    wp_apply wp_newMaster seed bs valid.1 valid.2 primitive convert64 convert66
      $$ [$ready $data] as %l %err ⟨data,%d,%chain,%wire,rest⟩
    iapply HΦ
    iframe
    by_cases zero : d = zero_val (GoArray w8 66)
    · rw [ite_eq_left zero]
      ileft
      isplitl []
      · ipureintro
        rw [Triple.masterTrace,ite_eq_left good]
        exact ⟨_,_,wire.1,wire.2,(ite_eq_left ((zero_wire d).mpr zero)).symm⟩
      iright
      iexact rest
    rw [ite_eq_right zero]
    iright
    iexists d,chain
    isplitl []
    · ipureintro
      rw [Triple.masterTrace,ite_eq_left good]
      exact ⟨_,_,wire.1,wire.2,(ite_eq_right (mt (zero_wire d).mp zero)).symm⟩
    iexact rest
  have bad : ¬(32 ≤ (transcriptBytes bs).size ∧ (transcriptBytes bs).size ≤ 64) := by omega
  iunfold bip32Ready at ready
  icases ready with ⟨#pkg,_⟩
  wp_apply wp_newMaster_bad_length seed (by omega) $$ [$pkg] as %err ⟨ptr,msg⟩
  iapply HΦ
  iframe
  ileft
  isplitl []
  · ipureintro
    rw [Triple.masterTrace,ite_eq_right bad]
  ileft
  iunfold parseFailure
  iexists err
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

end
end Perennial
