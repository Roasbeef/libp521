import BatchOrder
import BatchOutcome

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr
open github_com.roasbeef.libp521.internal.curve (Equation field scalar term)
open P521 P521.Spec

set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable [GooseExts]

private theorem row_status (x : BatchInput) (present : itemMissing x = false) :
    Batch.parsesAs (wireItem x) (itemRow x).isSome := by
  refine ⟨transcriptBytes (x.sig.take 66),transcriptBytes (x.sig.drop 66),?_,?_,?_,?_,?_⟩
  · apply Array.toList_inj.mp
    simp only [wireItem,transcriptBytes,Array.toList_append,List.toList_toArray,
      ← List.map_append,List.take_append_drop]
  · simp [wireItem,transcriptBytes,x.packedKeyLen]
  · simp [transcriptBytes,x.sigLen]
  · simp [transcriptBytes,x.sigLen]
  · simp only [wireItem,← prepareRow_exact,Option.isSome_map,itemRow,present,Bool.false_eq_true,ite_false]

private theorem all_prepared (xs : List BatchInput) (rs : List github_com.roasbeef.libp521.internal.curve.Equation)
    (ready : prepared xs rs xs.length) :
    ∀ item ∈ xs.map wireItem, Batch.parsesAs item true := by
  intro item h
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
  obtain ⟨_,row,_,someRow,_⟩ := ready i hi xs[i] (List.getElem?_eq_getElem hi)
  have present : itemMissing xs[i] = false := by
    unfold itemRow at someRow
    split at someRow
    · contradiction
    exact Bool.eq_false_iff.mpr (by assumption)
  simpa only [someRow,Option.isSome_some] using row_status xs[i] present

def batchReturn (xs : List BatchInput) (draws : List (List w8)) (ok : Bool) (err : GoInterface) :=
  (draws = [] ∧ ok = false ∧ err = interface.nil ∧ ∃ x ∈ xs, itemMissing x = true) ∨
  ((err ≠ interface.nil → ok = false) ∧
    Batch.manyTrace (fun t : term => decodeWords t.k') termPoint (xs.map wireItem)
      (draws.map transcriptBytes) (if err = interface.nil then some ok else none))

private theorem sampling_error (xs : List BatchInput) (lo : 2 ≤ xs.length)
    (rs : List github_com.roasbeef.libp521.internal.curve.Equation) (ready : prepared xs rs xs.length)
    (draws : List (List w8)) (ok : Bool) (err : GoInterface) (flag : ok = false)
    (failed : err ≠ interface.nil)
    (reason : draws = [] ∨ ∃ ds b, draws = ds ++ [b] ∧ ds.length + 1 < xs.length ∧
      coefficient (transcriptBytes b) = none) : batchReturn xs draws ok err := by
  refine Or.inr ⟨fun _ => flag,Or.inr (Or.inl ⟨ite_eq_right failed,by simpa using lo,
    all_prepared _ _ ready,?_⟩)⟩
  rcases reason with rfl | ⟨ds,b,rfl,room,reject⟩
  · exact Or.inl rfl
  exact Or.inr ⟨ds.map transcriptBytes,transcriptBytes b,by simp,by simpa using room,reject⟩

variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

-- Keep the bytes consumed on every exit, including the prefix read
-- before io.ReadFull returned an error.
theorem batch_return (xs : List BatchInput) (lo : 2 ≤ xs.length) (rand : GoInterface)
    (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF)
    (start : List w8) (eof : GoInterface) (unexpected : GoInterfaceOk)
    (ok : Bool) (err : GoInterface) :
    batchOutcome xs rand S E start eof (interface.ok unexpected) ok err ⊢
      ∃ draws : List (List w8), S (start ++ draws.flatten) ∗
        ⌜batchReturn xs draws ok err⌝ := by
  iintro result
  iunfold batchOutcome at result
  icases result with (⟨%bad,state⟩ | ⟨%rs,%ready,rest⟩)
  · iexists ([] : List (List w8))
    simp only [List.flatten_nil,List.append_nil]
    iframe
    ipureintro
    obtain ⟨⟨x,mem,failed⟩,flag,noerr⟩ := bad
    by_cases missing : itemMissing x = true
    · exact Or.inl ⟨rfl,flag,noerr,x,mem,missing⟩
    have status := row_status x (Bool.eq_false_iff.mpr missing)
    rw [failed] at status
    refine Or.inr ⟨fun ne => False.elim (ne noerr),Or.inl ⟨?_,rfl,wireItem x,
      List.mem_map_of_mem mem,status⟩⟩
    rw [ite_eq_left noerr,flag]
  by_cases nil : rand = interface.nil
  · rw [ite_eq_left nil]
    icases rest with ⟨state,fail⟩
    iunfold batchErr at fail
    icases fail with ⟨%flag,why⟩
    iunfold parseFailure at why
    icases why with ⟨%e,%eq,-⟩
    iexists ([] : List (List w8))
    simp only [List.flatten_nil,List.append_nil]
    iframe
    ipureintro
    exact sampling_error xs lo rs ready.2 [] ok err flag (by rw [eq.2]; simp) (Or.inl rfl)
  rw [ite_eq_right nil]
  icases rest with ⟨%draws,%good,more⟩
  by_cases full : draws.length + 1 = xs.length
  · rw [ite_eq_left full]
    icases more with ⟨state,%out⟩
    iexists draws
    iframe
    ipureintro
    obtain ⟨⟨ts,check⟩,ordered⟩ := ordered_batch xs rs draws ok ready.1 ready.2 good full out.2
    exact Or.inr ⟨fun ne => False.elim (ne out.1),Or.inr (Or.inr
      ⟨_,_,ts,ok,ordered,check,ite_eq_left out.1⟩)⟩
  rw [ite_eq_right full]
  icases more with ⟨%room,%ys,%readErr,state,read,fail⟩
  iexists (draws ++ [ys])
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  rw [← List.append_assoc]
  iframe
  iunfold io.readFullRes at read
  icases read with (%complete | ⟨%e,%bad,-⟩)
  · rw [ite_eq_left complete.2]
    icases fail with ⟨%reject,why⟩
    iunfold batchErr at why
    icases why with ⟨%flag,msg⟩
    iunfold parseFailure at msg
    icases msg with ⟨%e,%eq,-⟩
    ipureintro
    apply sampling_error xs lo rs ready.2 _ _ _ flag (by rw [eq.2]; simp)
    exact Or.inr ⟨draws,ys,rfl,room,by rw [sample_exact _ complete.1,ite_eq_right reject]⟩
  have failed : readErr ≠ interface.nil := by
    by_cases last : e = eof ∧ ys ≠ []
    · rw [bad.2.2.1 last]; simp
    rw [bad.2.2.2 last]
    exact bad.2.1
  rw [ite_eq_right failed]
  icases fail with %flag
  ipureintro
  apply sampling_error xs lo rs ready.2 _ _ _ flag.1 (by rw [flag.2]; exact failed)
  refine Or.inr ⟨draws,ys,rfl,room,?_⟩
  have short : (transcriptBytes ys).size ≠ 66 := by
    simpa [transcriptBytes] using Nat.ne_of_lt bad.1
  simp [coefficient,guard,short]

variable [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]
variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]

theorem wp_batch_return (items : GoSlice) (xs : List BatchInput)
    (lo : 2 ≤ xs.length) (hi : xs.length < 2^62)
    (primitive : ExpansionSpec (GF := GF) (functions crypto.sha3.SumSHAKE256 [])
      Spec.shake.expand (W64 98))
    (convert98 : SliceArraySpec (GF := GF) 98)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (rand : GoInterface) (Pre : List w8 → Nat → Prop) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (start : List w8)
    (eof : GoInterface) (unexpected : GoInterfaceOk)
    (ready : ∀ bs ys : List w8, ys.length < 66 → Pre (bs ++ ys) (66 - ys.length)) :
    {{ schnorrReady (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      items ↦* xs.map BatchInput.item ∗ ([∗list] x ∈ xs, itemData x) ∗
      (match rand with
        | .nil => True
        | .ok reader => io.readerOk reader Pre S E) ∗
      globalAddr io.EOF ↦□ eof ∗ globalAddr io.ErrUnexpectedEOF ↦□ (interface.ok unexpected) ∗
      S start }}
      (App (App (Val (@! BatchVerify)) (Val #items)) (Val #rand))
    {{ (ok : Bool) (err : GoInterface), RET (PairV #ok #err);
      items ↦* xs.map BatchInput.item ∗ ([∗list] x ∈ xs, itemData x) ∗
      ∃ draws : List (List w8), S (start ++ draws.flatten) ∗
        ⌜batchReturn xs draws ok err⌝ }} := by
  wp_start_folded as ⟨#init,#ioPkg,input,contents,reader,#eof,#unexpected,state⟩
  wp_apply wp_batch_many items xs lo hi primitive convert98 convert66 rand Pre S E
    start eof unexpected ready $$ [$init $ioPkg $input $contents $reader $eof $unexpected $state]
    as %ok %err ⟨input,contents,result⟩
  iapply HΦ
  iframe
  iapply batch_return xs lo rand S E start eof unexpected ok err
  iexact result

end
end Perennial
