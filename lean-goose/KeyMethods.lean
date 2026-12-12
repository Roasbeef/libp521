import KeyInit

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521
open P521.Spec

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

section
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.Assumptions]

theorem wp_pubKey_nil :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (Loc.null @!! go.GoType.PointerType PrivateKey.ty @!! go!"PubKey")) (Val #()))
    {{ RET #Loc.null; True }} := by
  wp_start
  wp_auto
  wp_end

-- Preserve the caller's share of the private key. If the inner call
-- succeeds, the returned pointer owns a separate public key.
theorem wp_pubKey (l : Loc) (k : PrivateKey) (dq : DFrac)
    [go.IsStrictlyComparable internal.curve.field.ty internal.curve.field]
    [go.IsStrictlyComparable internal.curve.scalar.ty internal.curve.scalar] :
    {{ keysReady (GF := GF) ∗ l ↦{dq} k }}
      (App (Val (l @!! go.GoType.PointerType PrivateKey.ty @!! go!"PubKey")) (Val #()))
    {{ (r : Loc), RET #r; l ↦{dq} k ∗
      ∃ (out : GoArray w8 67) (ok : Bool),
        ⌜if wideValue k.key'.arr < n ∧ wideValue k.key'.arr ≠ 0 then
          Compressed (Triple.accumulate (wideValue k.key'.arr) 105) out ok
        else ok = false ∧ out = zero_val (GoArray w8 67)⌝ ∗
        (if ok then r ↦ PublicKey.mk out else ⌜r = Loc.null⌝) }} := by
  wp_start as ⟨#ready,priv⟩
  iunfold keysReady at ready
  icases ready with ⟨#pkg,#table⟩
  wp_auto
  ihave %hl := typedPointsto_not_null _ _ _ $$ priv
  rw [decide_eq_false hl]
  wp_auto
  iStructNamed priv
  ihave %len := array_len _ _ _ _ $$ key
  wp_auto
  obtain ⟨⟨bs⟩⟩ := k
  wp_apply wp_PublicKey bs (by simp only at len; omega) $$ table as %out %ok %h
  ihave priv : (l ↦{dq} (PrivateKey.mk (array.mk 66 bs)) : IProp GF) $$ [key]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  cases ok <;> wp_auto
  · iapply HΦ
    iframe priv
    iexists out,false
    isplit
    · ipureintro
      exact h
    rw [ite_eq_right (by decide : false ≠ true)]
    ipureintro
    rfl
  · iapply HΦ
    iframe priv
    iexists out,true
    isplit
    · ipureintro
      exact h
    rw [ite_eq_left (rfl : true = true)]
    iexact «$r0»

-- Either nil argument short-circuits before the arrays are read.
theorem wp_public_equal_nil (r : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (Loc.null @!! go.GoType.PointerType PublicKey.ty @!! go!"IsEqual")) (Val #r))
    {{ RET #false; True }} := by
  wp_start
  wp_auto
  wp_end

theorem wp_public_equal_other_nil (l : Loc) (hl : l ≠ Loc.null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 }}
      (App (Val (l @!! go.GoType.PointerType PublicKey.ty @!! go!"IsEqual")) (Val #Loc.null))
    {{ RET #false; True }} := by
  wp_start
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  wp_end

-- Fractional ownership lets the two arguments alias.
theorem wp_public_equal (l r : Loc) (a b : PublicKey) (dl dr : DFrac)
    [go.IsStrictlyComparable (go.ArrayType 67 go.byte) (GoArray w8 67)] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521 ∗
      l ↦{dl} a ∗ r ↦{dr} b }}
      (App (Val (l @!! go.GoType.PointerType PublicKey.ty @!! go!"IsEqual")) (Val #r))
    {{ RET #(decide (a.key' = b.key')); l ↦{dl} a ∗ r ↦{dr} b }} := by
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 67 go.byte) (V := GoArray w8 67) a.key' b.key')
  wp_start as ⟨L,R⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ L
  ihave %hr := typedPointsto_not_null _ _ _ $$ R
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  rw [decide_eq_false hr]
  wp_auto
  iStructNamed L
  irename key => left
  iStructNamed R
  wp_auto
  iapply HΦ
  isplitl [left]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply typedPointsto_combine _ _ _ hr
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end

section
open github_com.roasbeef.libp521.schnorr
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.schnorr.Assumptions]

-- Either nil argument short-circuits before the arrays are read.
theorem wp_signature_equal_nil (r : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (Loc.null @!! go.GoType.PointerType Signature.ty @!! go!"IsEqual")) (Val #r))
    {{ RET #false; True }} := by
  wp_start
  wp_auto
  wp_end

theorem wp_signature_equal_other_nil (l : Loc) (hl : l ≠ Loc.null) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr }}
      (App (Val (l @!! go.GoType.PointerType Signature.ty @!! go!"IsEqual")) (Val #Loc.null))
    {{ RET #false; True }} := by
  wp_start
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  wp_end

-- Fractional ownership lets the two arguments alias.
theorem wp_signature_equal (l r : Loc) (a b : Signature) (dl dr : DFrac)
    [go.IsStrictlyComparable (go.ArrayType 132 go.byte) (GoArray w8 132)] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.schnorr ∗
      l ↦{dl} a ∗ r ↦{dr} b }}
      (App (Val (l @!! go.GoType.PointerType Signature.ty @!! go!"IsEqual")) (Val #r))
    {{ RET #(decide (a.data' = b.data')); l ↦{dl} a ∗ r ↦{dr} b }} := by
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable
    (t := go.ArrayType 132 go.byte) (V := GoArray w8 132) a.data' b.data')
  wp_start as ⟨L,R⟩
  ihave %hl := typedPointsto_not_null _ _ _ $$ L
  ihave %hr := typedPointsto_not_null _ _ _ $$ R
  wp_auto
  rw [decide_eq_false hl]
  wp_auto
  rw [decide_eq_false hr]
  wp_auto
  iStructNamed L
  irename data => left
  iStructNamed R
  wp_auto
  iapply HΦ
  isplitl [left]
  · iapply typedPointsto_combine _ _ _ hl
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply typedPointsto_combine _ _ _ hr
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end
end
end Perennial
