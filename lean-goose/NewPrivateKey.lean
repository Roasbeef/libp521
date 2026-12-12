import ParseKeys
import Perennial.Proof.io.Link

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521

set_option maxHeartbeats 6000000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.Assumptions]

theorem wp_new_private_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (@! NewPrivateKey)) (Val #interface.nil))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err);
      parseFailure p err (go!"missing randomness source") }} := by
  wp_start
  wp_auto
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

def maskSecret (xs : List w8) := xs.set 0 (xs.headD 0 &&& W8 1)

variable [go.IsStrictlyComparable github_com.roasbeef.libp521.internal.curve.field.ty
    github_com.roasbeef.libp521.internal.curve.field]

theorem wp_new_private (reader : GoInterfaceOk)
    (Pre : List w8 → Nat → Prop) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (start : List w8)
    (eof : GoInterface) (unexpected : GoInterfaceOk)
    (convert66 : SliceArraySpec (GF := GF) 66)
    [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]
    (ready : ∀ ys : List w8, ys.length < 66 → Pre (start ++ ys) (66 - ys.length)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗
      isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.readerOk reader Pre S E ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ (interface.ok unexpected) ∗
      S start }}
      (App (Val (@! NewPrivateKey))
        (Val #(interface.ok reader)))
    {{ (p : Loc) (err : GoInterface), RET (PairV #p #err); ∃ (ys : List w8) (readErr : GoInterface),
      S (start ++ ys) ∗ io.readFullRes E eof (interface.ok unexpected) start ys 66 readErr ∗
      if readErr = interface.nil then
        if wideValue (maskSecret ys) ≠ 0 ∧ wideValue (maskSecret ys) < P521.Spec.n then
          p ↦ PrivateKey.mk (array.mk 66 (maskSecret ys)) ∗ ⌜err = interface.nil⌝
        else parseFailure p err (go!"invalid private scalar")
      else ⌜p = Loc.null ∧ err = readErr⌝ }} := by
  wp_start as ⟨#reader,#eof,#unexpected,state⟩
  wp_auto
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 66 - W64 0 = W64 66 by rfl]
  let zeros := List.replicate 66 (W8 0)
  rw [show zero_val (GoArray w8 66) = array.mk 66 zeros by rfl]
  ihave data := slice_array buf_ptr 66 (array.mk 66 zeros) (by simp [zeros]) $$ buf
  wp_apply io.wp_ReadFull reader Pre S E start _ zeros eof (interface.ok unexpected) $$
    [$reader $eof $unexpected $state $data] as %n %err ⟨%ys,%len,buf,state,#result⟩
  · ipureintro
    exact ready
  rw [show zeros.length = 66 by rfl]
  cases err
  · rename_i failure
    wp_auto
    iapply HΦ
    iexists ys, interface.ok failure
    simp only [reduceCtorEq,ite_false]
    iframe result
    iframe
    ipureintro; simp

  -- ReadFull can return nil only after filling the entire buffer.
  -- This is the first point where Go can mask the first byte.
  ihave %full : (⌜ys.length = 66⌝ : IProp GF) $$ []
  · iunfold io.readFullRes at result
    icases result with (%success | ⟨%e,%bad,_⟩)
    · ipureintro; exact success.1
    exfalso
    by_cases last : e = eof ∧ ys ≠ []
    · have clash := bad.2.2.1 last
      contradiction
    exact bad.2.1 (bad.2.2.2 last).symm
  wp_auto
  simp only [ownSlice_unseal,ownSliceDef] at *
  icases buf with (%bad | ⟨bytes,-⟩)
  · have h := congrArg (fun x : GoSlice => x.len) bad.1
    exact False.elim ((by decide : W64 66 ≠ W64 0) h)
  rw [show sint.Z (W64 66) = 66 by rfl,show zeros.drop ys.length = [] by simp [zeros,full],
      List.append_nil]
  -- Only the low bit of the first byte belongs to the 521-bit sample.
  obtain _ | ⟨x,xs⟩ := ys
  · contradiction
  rw [show sint.Z (W64 0) = 0 by rfl]
  icases array_acc (V := w8) buf_ptr 0 _ 66 (array.mk 66 (x :: xs)) x
    (by decide) (by rfl) $$ bytes with ⟨slot,back⟩
  wp_auto
  ispecialize back $$ slot
  have len' : (maskSecret (x :: xs)).length = 66 := by simpa [maskSecret] using full
  have eq : (array.mk 66 (x :: xs)).arr.set (Int.toNat 0) (x &&& W8 1) = maskSecret (x :: xs) := rfl
  rw [eq]
  ihave masked := slice_array buf_ptr 66 (array.mk 66 (maskSecret (x :: xs)))
    (by change (maskSecret (x :: xs)).length < _; omega) $$ back
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 66 - W64 0 = W64 66 by rfl]
  wp_apply wp_parsePrivate _ _ (DFrac.own 1) len' convert66 $$ [$masked] as %p %err ⟨-,parsed⟩
  iapply HΦ
  iexists (x :: xs),interface.nil
  simp only [ite_true]
  iframe result
  iframe

end
end Perennial
