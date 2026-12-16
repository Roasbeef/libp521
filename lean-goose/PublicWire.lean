import PublicTrace
import Derive

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.bip32
open P521 P521.Spec

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem public_parent_input (tag : w8) (bs : List w8) (pk : GoArray w8 67) (ok : Bool)
    (pub : tag ≠ W8 0) (h : NodePublic tag bs pk ok) :
    ok = true ∧ transcriptBytes pk.arr = #[UInt8.ofBitVec tag] ++ transcriptBytes bs := by
  rw [NodePublic,ite_eq_right pub] at h
  refine ⟨h.1,?_⟩
  rw [h.2]
  apply Array.toList_inj.mp
  simp [transcriptBytes]

private theorem encoded_child (q : Triple) (pk : GoArray w8 67) (ok : Bool)
    (chain : Bytes) (h : Compressed q pk ok) :
    (if ok then some (transcriptBytes pk.arr,chain) else none) = Triple.withChain q chain := by
  unfold Compressed at h
  unfold Triple.withChain
  split at h
  · rename_i inf
    rw [h.1,ite_eq_left inf]
    rfl
  · rename_i finite
    rw [h.1,ite_eq_right finite]
    exact congrArg (fun k => some (k,chain)) h.2

private theorem mapBranch {P Q R S T : Prop} [Decidable P]
    (h : if P then Q else R) (yes : Q → S) (no : R → T) :
    if P then S else T := by
  split at h
  · rename_i p
    rw [ite_eq_left p]
    exact yes h
  · rename_i p
    rw [ite_eq_right p]
    exact no h

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

-- A public node contains the exact encoding returned by compression.
-- The failure branch retains the public child error in either case.
theorem public_child_trace (sp : Spec.Profile) (tag : w8) (pub : tag ≠ W8 0)
    (bs : List w8) (cc : Bytes) (i : Nat) (ts : List w8) (chain : GoArray w8 64)
    (r : Loc) (err : GoInterface)
    (wire : let node := Spec.split sp "hd/normal"
              [cc,packSEC (#[UInt8.ofBitVec tag] ++ transcriptBytes bs),be 4 i]
            transcriptBytes ts = be 66 node.1 ∧ transcriptBytes chain.arr = node.2) :
    childResult (GF := GF) tag bs ts chain r err ⊢
      (⌜Triple.publicTrace sp (UInt8.ofBitVec tag) (transcriptBytes bs) cc i none⌝ ∗
        parseFailure r err (go!"invalid public child")) ∨
      (∃ pk : GoArray w8 67,
        ⌜Triple.publicTrace sp (UInt8.ofBitVec tag) (transcriptBytes bs) cc i
          (some (transcriptBytes pk.arr,transcriptBytes chain.arr))⌝ ∗
        r ↦ ExtendedKey.mk pk chain ∗ ⌜err = interface.nil⌝) := by
  rw [childResult,ite_eq_right pub]
  iintro h
  icases h with ⟨%pk,%ok,%val,res⟩
  have trace : Triple.publicTrace sp (UInt8.ofBitVec tag) (transcriptBytes bs) cc i
      (if ok then some (transcriptBytes pk.arr,transcriptBytes chain.arr) else none) := by
    refine ⟨_,_,wire.1,wire.2,?_⟩
    dsimp only
    have both := mapBranch val (encoded_child _ _ _ (transcriptBytes chain.arr))
      (fun fail => show (if ok then some (transcriptBytes pk.arr,transcriptBytes chain.arr)
          else none) = none by rw [fail.1]; rfl)
    unfold CanLift liftTriple rootValue rhsValue wideValue transcriptBytes at both
    simp only [transcriptBytes,show (UInt8.ofBitVec tag - 2).toNat = (tag - W8 2).toNat by rfl] at both ⊢
    exact both
  cases ok <;> simp only [Bool.false_eq_true,↓reduceIte] at *
  · ileft
    isplitl []
    · ipureintro
      exact trace
    iexact res
  · iright
    iexists pk
    isplitl []
    · ipureintro
      exact trace
    iexact res

end
end Perennial
