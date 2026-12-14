import HDTrace
import Derive

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.bip32
open P521 P521.Spec

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

theorem normal_input (bs : List w8) (i : Nat) (lo : i < 2^31)
    (pk : GoArray w8 67) (ok : Bool) (h : NodePublic (W8 0) bs pk ok)
    (valid : wideValue bs < n ∧ wideValue bs ≠ 0)
    (finite : (Triple.accumulate (wideValue bs) 105).z ≠ 0) :
    ok = true ∧
    Triple.privateInput (transcriptBytes bs) i "hd/normal" (transcriptBytes pk.arr) := by
  rw [NodePublic,ite_eq_left rfl,ite_eq_left valid,Compressed,ite_eq_right finite] at h
  rw [Triple.privateInput,ite_eq_right (Nat.not_le_of_lt lo)]
  exact ⟨h.1,rfl,finite,h.2⟩

theorem zero_wire (d : GoArray w8 66) :
    transcriptBytes d.arr = Array.replicate 66 (0 : UInt8) ↔
      d = zero_val (GoArray w8 66) := by
  obtain ⟨xs⟩ := d
  change (xs.map UInt8.ofBitVec).toArray = _ ↔
    array.mk 66 xs = array.mk 66 (List.replicate 66 (W8 0))
  rw [← Array.toList_inj, List.toList_toArray, Array.toList_replicate]
  constructor
  · intro h
    have eq := congrArg (List.map UInt8.toBitVec) h
    simp [Function.comp_def] at eq
    exact congrArg (array.mk 66) eq
  · intro h
    cases h
    simp

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

-- Keep ownership of the new extended key on success and the error
-- object on failure. The same rule consumes either private split.
theorem private_child_trace (sp : Spec.Profile) (bs : List w8) (cc : Bytes)
    (i : Nat) (label : String) (input : Bytes) (ts : List w8) (chain : GoArray w8 64)
    (r : Loc) (err : GoInterface)
    (path : Triple.privateInput (transcriptBytes bs) i label input)
    (wire : let node := Spec.split sp label [cc,if 2^31 ≤ i then input else packSEC input,be 4 i]
            transcriptBytes ts = be 66 node.1 ∧ transcriptBytes chain.arr = node.2) :
    childResult (GF := GF) (W8 0) bs ts chain r err ⊢
      (⌜Triple.privateTrace sp (transcriptBytes bs) cc i none⌝ ∗
        (parseFailure r err (go!"invalid private scalar") ∨
         parseFailure r err (go!"invalid zero private key"))) ∨
      (∃ d : GoArray w8 66,
        ⌜Triple.privateTrace sp (transcriptBytes bs) cc i
          (some (transcriptBytes d.arr,transcriptBytes chain.arr))⌝ ∗
        r ↦ ExtendedKey.mk (array.mk 67 (W8 0 :: d.arr)) chain ∗ ⌜err = interface.nil⌝) := by
  rw [childResult,ite_eq_left rfl]
  split
  · rename_i valid
    change num (transcriptBytes bs) < n ∧ num (transcriptBytes ts) < n at valid
    iintro h
    icases h with ⟨%d,%eq,res⟩
    by_cases zero : d = zero_val (GoArray w8 66)
    · rw [ite_eq_left zero]
      ileft
      isplitl []
      · ipureintro
        refine ⟨label,input,path,_,_,wire.1,wire.2,?_⟩
        rw [ite_eq_left valid]
        exact ⟨_,eq,(ite_eq_left ((zero_wire d).mpr zero)).symm⟩
      iright
      iexact res
    · rw [ite_eq_right zero]
      iright
      iexists d
      iframe
      ipureintro
      refine ⟨label,input,path,_,_,wire.1,wire.2,?_⟩
      rw [ite_eq_left valid]
      exact ⟨_,eq,(ite_eq_right (mt (zero_wire d).mp zero)).symm⟩
  · rename_i invalid
    change ¬ (num (transcriptBytes bs) < n ∧ num (transcriptBytes ts) < n) at invalid
    iintro h
    ileft
    isplitl []
    · ipureintro
      refine ⟨label,input,path,_,_,wire.1,wire.2,?_⟩
      rw [ite_eq_right invalid]
    ileft
    iexact h

end
end Perennial
