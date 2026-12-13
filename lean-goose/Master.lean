import Split
import ParseKeys
import PrivateNode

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

-- The length errors are covered by wp_newMaster_bad_length.
theorem wp_newMaster (seed : GoSlice) (bs : List w8)
    (lo : 32 ≤ sint.Z seed.len) (hi : sint.Z seed.len ≤ 64)
    (primitive : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 130))
    (convert64 : SliceArraySpec (GF := GF) 64)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)] :
    {{ bip32Ready (GF := GF) ∗ seed ↦* bs }}
      (App (Val (@! NewMaster)) (Val #seed))
    {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); seed ↦* bs ∗
      ∃ (d : GoArray w8 66) (chain : GoArray w8 64),
        ⌜let node := Spec.split Spec.shake "hd/master" [transcriptBytes bs];
          transcriptBytes d.arr = Spec.be 66 node.1 ∧ transcriptBytes chain.arr = node.2⌝ ∗
        if d = zero_val (GoArray w8 66) then parseFailure l err (go!"invalid zero private key")
        else l ↦ ExtendedKey.mk (array.mk 67 (W8 0 :: d.arr)) chain ∗ ⌜err = interface.nil⌝ }} := by
  wp_start as ⟨#ready,data⟩
  iunfold bip32Ready at ready
  icases ready with ⟨#pkg,#curve⟩
  iunfold curveReady at curve
  icases curve with ⟨#initialized,_⟩
  wp_auto
  rw [decide_eq_false (show ¬sint.Z seed.len < sint.Z (W64 32) from Int.not_lt.mpr lo)]
  wp_auto
  rw [decide_eq_false (show ¬sint.Z (W64 64) < sint.Z seed.len from Int.not_lt.mpr hi)]
  wp_auto
  wp_apply wp_shakeProfile
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [seed]
  isplitr
  · ipureintro; rfl
  iintro %loc ⟨headers,-⟩
  wp_auto
  wp_apply wp_split (Profile.mk (go!"SHAKE256") (functions crypto.sha3.SumSHAKE256 []))
    Spec.shake (go!"hd/master") "hd/master" _ [seed] [bs] (DFrac.own 1) (DFrac.own 1)
    rfl rfl rfl primitive convert64 convert66 $$ [headers data] as %d %chain ⟨-,inputs,%result⟩
  · iframe
    simp only [List.zip_cons_cons,List.zip_nil_left]
    iframe
    iapply BigSepL.bigSepL_nil.2
    iempintro
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨data,-⟩
  by_cases zero : d = zero_val (GoArray w8 66)
  · subst d
    wp_apply wp_privateKey_zero chain as %err ⟨ptr,msg⟩
    iapply HΦ
    iframe
    iexists (zero_val (GoArray w8 66)), chain
    simp only [ite_true]
    isplitr
    · ipureintro
      exact result
    iunfold parseFailure
    iexists err
    iframe
    ipureintro
    exact ⟨rfl,rfl⟩
  · have size : d.arr.length = 66 := by
      have eq := congrArg Array.size result.1
      simpa [transcriptBytes,be] using eq
    wp_apply wp_privateKey d.arr size zero chain as %l node
    iapply HΦ
    iframe
    iexists d, chain
    rw [ite_eq_right zero]
    iframe
    ipureintro
    exact ⟨result,rfl⟩

end
end Perennial
