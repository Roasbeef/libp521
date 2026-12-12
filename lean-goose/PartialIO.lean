import SessionRead
import ParseKeys
import Perennial.Proof.io.Link

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2

set_option maxHeartbeats 6000000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]

-- The writer receives exactly this buffer once. Returning ownership
-- of its bytes preserves the partial signature. The caller chooses
-- what evidence to keep about the count and error.
def WriteOnce (writer : GoInterfaceOk) (xs : List w8) (done : w64 → GoInterface → IProp GF) :
    IProp GF :=
  iprop(∀ (buf : GoSlice) (Φ : val → IProp GF), buf ↦* xs -∗
    ▷ (∀ (n : w64) (err : GoInterface), buf ↦* xs -∗ done n err -∗ Φ (PairV #n #err)) -∗
    WP (App (Val #(methods writer.ty go!"Write" writer.v)) (Val #buf)) {{ Φ }})

theorem wp_partial_encode (l : Loc) (p : PartialSignature) (writer : GoInterfaceOk)
    (done : w64 → GoInterface → IProp GF) (short : GoInterface) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      globalAddr io.ErrShortWrite ↦□ short ∗ l ↦ p ∗ WriteOnce writer p.z'.arr done }}
      (App (Val (l @!! go.GoType.PointerType PartialSignature.ty @!! go!"Encode"))
        (Val #(interface.ok writer)))
    {{ (err : GoInterface), RET #err; l ↦ p ∗
      ∃ (n : w64) (e : GoInterface), done n e ∗
        ⌜err = if e = interface.nil ∧ n ≠ W64 66 then short else e⌝ }} := by
  wp_start as ⟨#short,share,write⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ share
  iStructNamed share
  wp_auto
  ihave %len := array_len _ _ _ _ $$ z
  change (66 : Int) = ↑p.z'.arr.length at len
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 66 - W64 0 = W64 66 by rfl]
  let addr := l.[PartialSignature, go!"z"]
  ihave data := slice_array addr 66 p.z' (by omega) $$ z
  wp_bind (App (Val #(methods writer.ty go!"Write" writer.v)) _)
  iunfold WriteOnce at write
  iapply write $$ data
  imodintro
  iintro %n %e data result
  simp only [ownSlice_unseal,ownSliceDef] at *
  icases data with (%bad | ⟨bytes,-⟩)
  · have h := congrArg (fun x : GoSlice => x.len) bad.1
    exact False.elim ((by decide : W64 66 ≠ W64 0) h)
  rw [show sint.Z (W64 66) = 66 by rfl]
  ihave share : (l ↦ p : IProp GF) $$ [bytes]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_auto
  -- A writer error takes precedence over a mismatched count.
  cases e <;> wp_auto
  rotate_left
  · wp_if_destruct
    · iapply HΦ
      iframe
      ipureintro
      simp
    · iapply HΦ
      iframe
      ipureintro
      rw [ite_eq_left (And.intro rfl Hif)]
  · iapply HΦ
    iframe
    ipureintro
    simp

variable [go.IsStrictlyComparable github_com.roasbeef.libp521.internal.curve.field.ty
    github_com.roasbeef.libp521.internal.curve.field]

theorem wp_partial_decode (l : Loc) (p : PartialSignature) (reader : GoInterfaceOk)
    (Pre : List w8 → Nat → Prop) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (start : List w8)
    (eof : GoInterface) (unexpected : GoInterfaceOk)
    (ready : ∀ ys : List w8, ys.length < 66 → Pre (start ++ ys) (66 - ys.length)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.readerOk reader Pre S E ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ (interface.ok unexpected) ∗
      S start ∗ l ↦ p }}
      (App (Val (l @!! go.GoType.PointerType PartialSignature.ty @!! go!"Decode"))
        (Val #(interface.ok reader)))
    {{ (err : GoInterface), RET #err; ∃ (ys : List w8) (readErr : GoInterface),
      S (start ++ ys) ∗ io.readFullRes E eof (interface.ok unexpected) start ys 66 readErr ∗
      if readErr = interface.nil then
        if wideValue ys < P521.Spec.n then
          l ↦ PartialSignature.mk (array.mk 66 ys) ∗ ⌜err = interface.nil⌝
        else l ↦ p ∗ parseFailure Loc.null err (go!"noncanonical response")
      else l ↦ p ∗ ⌜err = readErr⌝ }} := by
  wp_start as ⟨#reader,#eof,#unexpected,state,share⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ share
  wp_auto
  rw [show sint.Z (W64 0) = 0 by rfl,go.arrayIndexRef_0,show W64 66 - W64 0 = W64 66 by rfl]
  let zeros := List.replicate 66 (W8 0)
  rw [show zero_val (GoArray w8 66) = array.mk 66 zeros by rfl]
  ihave data := slice_array z_ptr 66 (array.mk 66 zeros) (by simp [zeros]) $$ z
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

  -- ReadFull can return nil only after filling the entire buffer.
  -- This is the first point where the decoder can inspect the scalar.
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
  wp_auto
  wp_apply wp_ValidScalar ys full
  wp_if_destruct
  · iapply HΦ
    iexists ys, interface.nil
    simp only [ite_true,ite_eq_left Hif]
    iframe result
    iframe
  wp_apply errors.New.wp_proof _ as %e ⟨ptr,msg⟩
  iapply HΦ
  iexists ys, interface.nil
  simp only [ite_true,ite_eq_right Hif]
  iframe result
  iframe
  iunfold parseFailure
  iexists e
  iframe
  ipureintro
  exact ⟨rfl,rfl⟩

end
end Perennial
