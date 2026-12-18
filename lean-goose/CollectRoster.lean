import SignRoster

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.schnorr.musig2

set_option maxHeartbeats 12000000

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.musig2.Assumptions]


open github_com.roasbeef.libp521.internal.curve (PublicNonce field scalar)
open github_com.roasbeef.libp521.schnorr (Signature)
open P521 P521.Spec
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

variable [go.IsStrictlyComparable field.ty field] [go.IsStrictlyComparable scalar.ty scalar]
variable [go.IsStrictlyComparable (go.ArrayType 66 go.byte) (GoArray w8 66)]

-- The caller can submit an arbitrary share. Only the final call
-- checks the equations. Preserve the slot invariant on every exit,
-- including an invalid last share or a failed signature parse.
theorem wp_collect_roster (l r ptr : Loc) (st : round) (z : ShareBytes)
    (room : st.numShares' ≠ st.shares'.len)
    (m : List w8) (keys : List (GoArray w8 66)) (ws : List scalar) (ns : List PublicNonce)
    (xs received : List ShareBytes) (own : ShareBytes) (pair : PublicNonce)
    (nonces : NonceRoster st.index' st.shares'.len st.shares'.len pair ns)
    (roster : ShareRoster st.index' st.numShares' st.shares'.len own received xs)
    (kw : ∀ k ∈ keys, k.arr.length = 66)
    (weights : ∀ w ∈ ws, CanonicalScalar w) (count : ws.length = keys.length)
    (tweakOk : CanonicalScalar st.group'.tweak')
    (sp : Spec.Profile) (hid : transcriptBytes st.group'.suite'.id' = Spec.text sp.id)
    (primitive : ExpansionSpec (GF := GF) st.group'.suite'.expand' sp.expand (W64 66))
    (expand32 : ExpansionSpec (GF := GF) st.group'.suite'.expand' sp.expand (W64 32))
    (convert32 : SliceArraySpec (GF := GF) 32)
    (convert66 : SliceArraySpec (GF := GF) 66)
    (convert132 : SliceArraySpec (GF := GF) 132) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr.musig2 ∗
      curveReady ∗ l ↦ Session.mk r ∗ r ↦ st ∗ ptr ↦ PartialSignature.mk z ∗
      st.group'.keys' ↦*□ keys ∗ st.group'.weights' ↦*□ ws ∗ st.nonces' ↦* ns ∗
      st.shares' ↦* xs ∗ st.group'.message' ↦* m }}
      (App (Val (l @!! go.GoType.PointerType Session.ty @!! go!"CombineSig")) (Val #ptr))
    {{ (done : Bool) (err : GoInterface), RET (PairV #done #err);
      l ↦ Session.mk r ∗ ptr ↦ PartialSignature.mk z ∗
      st.group'.keys' ↦*□ keys ∗ st.group'.weights' ↦*□ ws ∗ st.nonces' ↦* ns ∗
      st.shares' ↦* submitted st xs z ∗ st.group'.message' ↦* m ∗
      ⌜ShareRoster st.index' (collected st).numShares' st.shares'.len own
        (received ++ [z]) (submitted st xs z)⌝ ∗
      collectionResult r st sp m keys ws ns (submitted st xs z) done err }} := by
  wp_start_folded as ⟨#ready,session,state,share,#keys,#weights,pairs,items,msg⟩
  ihave %hp := typedPointsto_not_null _ _ _ $$ share
  iStructNamed share
  ihave %width := array_len _ _ _ _ $$ z
  ihave share : (ptr ↦ PartialSignature.mk z : IProp GF) $$ [z]
  · iapply typedPointsto_combine _ _ _ hp
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  have next := roster.collected room z (by omega)
  wp_apply wp_combineSig l r ptr st z next.1 m keys ws ns xs DFrac.discard
    nonces.width kw roster.width weights count tweakOk sp hid primitive expand32 convert32 convert66 convert132
    $$ [$ready $session $state $share $keys $weights $pairs $items $msg]
    as %done %err ⟨session,share,_,_,pairs,items,msg,result⟩
  iapply HΦ
  iframe
  ipureintro
  exact next.2.1

end
end Perennial
