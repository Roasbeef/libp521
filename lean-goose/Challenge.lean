import HashScalar

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521
set_option maxHeartbeats 5000000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_challenge (pr : Profile) (sp : Spec.Profile)
    (r pk : List w8) (hr : r.length = 66) (hp : pk.length = 66)
    (msg : GoSlice) (m : List w8)
    (hid : transcriptBytes pr.id' = Spec.text sp.id)
    (expand32 : ExpansionSpec (GF := GF) pr.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve ∗
      msg ↦* m }}
      (App (App (App (Val (pr @!! Profile.ty @!! go!"challenge"))
        (Val #(array.mk 66 r))) (Val #(array.mk 66 pk))) (Val #msg))
    {{ (out : GoArray w64 9), RET #out; msg ↦* m ∗
      ⌜out.arr.length = 9 ∧ decodeWords out = Spec.shortChallenge sp
        [transcriptBytes r,transcriptBytes pk,transcriptBytes m]⌝ }} := by
  wp_start as message
  wp_auto

  -- The variadic call constructs a slice of three headers. The first
  -- two refer to the local array copies and the last to the caller.
  rw [show sint.Z (W64 0) = 0 by rfl, go.arrayIndexRef_0,go.arrayIndexRef_0,
    show W64 66 - W64 0 = W64 66 by rfl]
  let rs := slice.mk r_ptr (W64 66) (W64 66)
  let ps := slice.mk pk_ptr (W64 66) (W64 66)
  wp_apply wp_slice_literal (V := GoSlice) (t := go.SliceType go.byte) [rs,ps,msg]
  isplitr
  · ipureintro; rfl
  iintro %loc ⟨headers,-⟩
  ihave rb := slice_array r_ptr 66 (array.mk 66 r) (by simp [hr]) $$ r
  ihave pb := slice_array pk_ptr 66 (array.mk 66 pk) (by simp [hp]) $$ pk
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_expand pr sp (W64 32) (go!"schnorr/challenge") "schnorr/challenge"
    _ [rs,ps,msg] [r,pk,m] (DFrac.own 1) (DFrac.own 1) rfl (by decide) hid (by decide)
    expand32 $$ [headers rb pb message] as %out ⟨-,inputs,result⟩
  · iframe
    simp only [List.zip_cons_cons,List.zip_nil_left]
    iframe
    iapply BigSepL.bigSepL_nil.2
    iempintro
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ inputs with ⟨-,tail⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ tail with ⟨-,last⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ last with ⟨message,-⟩
  icases result with ⟨%bs,bytes,-,%h⟩
  have len : bs.length = 32 := h.1
  wp_apply convert32 out bs (DFrac.own 1) len $$ bytes as bytes
  wp_apply wp_decodeChallenge bs len as %z %hz
  iapply HΦ
  iframe
  ipureintro
  refine ⟨hz.1,?_⟩
  rw [hz.2]
  change Spec.num (transcriptBytes bs) % (2^256) = _
  rw [h.2]
  rfl

end
end Perennial
