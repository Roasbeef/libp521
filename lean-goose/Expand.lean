import Frame

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521
set_option maxHeartbeats 5000000

def transcriptBytes (xs : List w8) := (xs.map UInt8.ofBitVec).toArray

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- The callback receives the complete transcript and the requested
-- byte count. Its implementation is a separate proof obligation.
def ExpansionSpec (f : GoFunc) (expand : Bytes → Nat → Bytes) (size : w64) : Prop :=
    ∀ (b : GoSlice) (xs : List w8), 0 ≤ sint.Z size →
      {{ (b ↦* xs ∗ ownSliceCap w8 b (DFrac.own 1) : IProp GF) }}
        (App (App (Val #f) (Val #b)) (Val #size))
      {{ (out : GoSlice), RET #out; ∃ bs : List w8,
        out ↦* bs ∗ ownSliceCap w8 out (DFrac.own 1) ∗
        ⌜bs.length = size.toNat ∧ transcriptBytes bs = expand (transcriptBytes xs) size.toNat⌝ }}

theorem wp_expand (pr : Profile) (sp : Spec.Profile) (size : w64) (purpose : GoString)
    (label : String) (parts : GoSlice) (sls : List GoSlice) (fields : List (List w8))
    (dq dq' : DFrac) (hlen : sls.length = fields.length) (pos : 0 ≤ sint.Z size)
    (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (htag : transcriptBytes purpose = Spec.text label)
    (primitive : ExpansionSpec (GF := GF) pr.expand' sp.expand size) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      parts ↦*{dq} sls ∗ ([∗list] p ∈ sls.zip fields, p.1 ↦*{dq'} p.2) }}
      (App (App (App (Val (pr @!! Profile.ty @!! go!"Expand")) (Val #size))
        (Val #purpose)) (Val #parts))
    {{ (out : GoSlice), RET #out;
      parts ↦*{dq} sls ∗ ([∗list] p ∈ sls.zip fields, p.1 ↦*{dq'} p.2) ∗
      ∃ bs : List w8, out ↦* bs ∗ ownSliceCap w8 out (DFrac.own 1) ∗
      ⌜bs.length = size.toNat ∧
        transcriptBytes bs = Spec.derive sp size.toNat label (fields.map transcriptBytes)⌝ }} := by
  wp_start as ⟨headers,inputs⟩
  wp_auto
  -- The first three fields are strings. The output size follows as
  -- one unframed big-endian word.
  wp_apply wp_string_to_bytes _ as %domain ⟨dom,-⟩
  wp_apply wp_frame slice.nil domain [] _ (DFrac.own 1) $$ [dom] as %first ⟨%e1,b1,c1,-⟩
  · iframe
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_apply wp_string_to_bytes _ as %idbuf ⟨idbytes,-⟩
  wp_apply wp_frame first idbuf _ _ (DFrac.own 1) $$ [$b1 $c1 $idbytes]
    as %second ⟨%e2,b2,c2,-⟩
  wp_apply wp_string_to_bytes _ as %tagbuf ⟨tagbytes,-⟩
  wp_apply wp_frame second tagbuf _ _ (DFrac.own 1) $$ [$b2 $c2 $tagbytes]
    as %third ⟨%e3,b3,c3,-⟩
  wp_apply wp_global_append64 third _ size $$ [$b3 $c3] as %start ⟨bytes,cap⟩

  let header := Spec.frame (Spec.text "libp521/v6") ++ Spec.frame (Spec.text sp.id) ++
    Spec.frame (Spec.text label) ++ Spec.be 8 size.toNat
  let framed := fun (k : Nat) => ((fields.take k).map transcriptBytes).foldl
    (fun acc a => acc ++ Spec.frame a) header
  let init := [] ++ (u64Le domain.len).reverse ++ (go!"libp521/v6") ++
    (u64Le idbuf.len).reverse ++ pr.id' ++ (u64Le tagbuf.len).reverse ++ purpose ++
    (u64Le size).reverse
  have initial : transcriptBytes init = header := by
    have cat (a b : List UInt8) : (a ++ b).toArray = a.toArray ++ b.toArray := by
      apply Array.toList_inj.mp
      simp
    unfold transcriptBytes at hid htag ⊢
    unfold init
    rw [List.map_append, cat, be_word, e3, e2, e1, hid, htag]
    rw [show (List.map UInt8.ofBitVec []).toArray = #[] by rfl, Array.empty_append]
    have magic : transcriptBytes (go!"libp521/v6") = Spec.text "libp521/v6" := by decide
    unfold transcriptBytes at magic
    rw [magic]

  -- After j iterations the destination holds the header and exactly
  -- the first j fields. Each read restores the borrowed input slice.
  ihave HI : iprop(∃ (j : w64) (prev dst : GoSlice) (zs : List w8),
      "i" ∷ i_ptr ↦ j ∗ "p" ∷ p_ptr ↦ prev ∗ "buf" ∷ buf_ptr ↦ dst ∗
      "bytes" ∷ dst ↦* zs ∗ "cap" ∷ ownSliceCap w8 dst (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ (sls.length : Int)⌝ ∗
      "%content" ∷ ⌜transcriptBytes zs = framed (sint.nat j)⌝) $$ [i p buf bytes cap]
  · iexists (W64 0), _, start, init
    iframe
    ipureintro
    exact ⟨⟨by decide,by rw [show sint.Z (W64 0) = 0 by rfl]; omega⟩,initial⟩
  wp_for HI
  wp_if_destruct
  · ihave %sizes := ownSlice_len _ _ _ $$ headers
    have lt : sint.nat j < sls.length := by word
    obtain ⟨sl,hs⟩ : ∃ sl, sls[sint.nat j]? = some sl := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨xs,hx⟩ : ∃ xs, fields[sint.nat j]? = some xs :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have hz : (sls.zip fields)[sint.nat j]? = some (sl,xs) := by
      simp [List.getElem?_zip_eq_some,hs,hx]
    simp only [show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z parts.len from ⟨Hj.1,Hif⟩]
    wp_apply wp_load_slice_index parts (sint.Z j) sls dq sl Hj.1 $$ [headers] as headers
    · iframe; ipureintro; exact hs
    icases (BigSepL.bigSepL_lookup_acc (PROP := IProp GF) hz).1 $$ inputs with ⟨src,restore⟩
    wp_apply wp_frame dst sl zs xs dq' $$ [$bytes $cap $src] as %next ⟨%eq,bytes,cap,src⟩
    ispecialize restore $$ %(sl,xs) src
    have same : (sls.zip fields).set (sint.nat j) (sl,xs) = sls.zip fields := by
      obtain ⟨lt',he⟩ := List.getElem?_eq_some_iff.mp hz
      rw [← he]
      exact List.set_getElem_self lt'
    rw [same]
    wp_for_post
    iframe
    iexists (j + W64 1), sl, next, (zs ++ (u64Le sl.len).reverse ++ xs)
    iframe
    ipureintro
    refine ⟨by word,?_⟩
    rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
    unfold framed
    rw [List.take_add_one, hx]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact eq.trans (congrArg (fun a => a ++ Spec.frame (transcriptBytes xs)) content)
  · -- The callback sees the completed transcript even for zero fields.
    ihave %sizes := ownSlice_len _ _ _ $$ headers
    have done : sint.nat j = fields.length := by word
    wp_apply primitive dst zs pos $$ [$bytes $cap] as %out result
    icases result with ⟨%bs,outbuf,outcap,%res⟩
    iapply HΦ
    iframe
    ipureintro
    rw [done] at content
    unfold framed at content
    rw [List.take_length] at content
    refine ⟨res.1,?_⟩
    rw [res.2, content]
    rfl

end
end Perennial
