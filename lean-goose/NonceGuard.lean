import Perennial.Proof.sync.atomic.Link

namespace Perennial
noncomputable section
open sync.atomic
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : sync.atomic.Assumptions]

-- The signing closure exchanges the flag before inspecting the roster.
-- Its caller may open an invariant at the underlying 32-bit exchange.
theorem wp_nonce_swap (u : Loc) :
    ⊢ ∀ Φ : val → IProp GF, isPkgInit (PROP := IProp GF) pkg_id.sync.atomic -∗
      (|={⊤,∅}=> ▷ ∃ old : Bool, ownBool u (DFrac.own 1) old ∗
        (ownBool u (DFrac.own 1) true ={∅,⊤}=∗ Φ #old)) -∗
      WP (App (Val (u @!! go.GoType.PointerType sync.atomic.Bool'.ty @!! go!"Swap"))
        (Val #true)) {{ Φ }} := by
  wp_start as _
  wp_auto
  wp_apply sync.atomic.wp_b32
  wp_apply_core sync.atomic.wp_SwapUint32 $$ [] [HΦ old]
  · iPkgInit
  imod HΦ with ⟨%prior,flag,restore⟩
  imodintro
  inext
  simp only [ownBool_unseal,ownBoolDef]
  ihave %nn := typedPointsto_not_null _ _ _ $$ flag
  iStructNamed flag
  iexists (b32w prior)
  iframe v
  iintro updated
  imod restore $$ [- old] with finish
  · iapply typedPointsto_combine _ _ _ nn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  imodintro
  wp_auto
  cases prior <;> simp [b32w] <;> iexact finish

-- Under exclusive ownership we can track the exact return value and
-- reuse the postcondition for another call, which then returns true.
theorem wp_nonce_swap_owned (u : Loc) (prior : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ ownBool u (DFrac.own 1) prior }}
      (App (Val (u @!! go.GoType.PointerType sync.atomic.Bool'.ty @!! go!"Swap"))
        (Val #true))
    {{ RET #prior; ownBool u (DFrac.own 1) true }} := by
  iintro %Φ ⟨#pkg,flag⟩ post
  iapply wp_nonce_swap $$ pkg
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro mask
  inext
  iexists prior
  iframe flag
  iintro updated
  imod mask with -
  imodintro
  iapply post
  iexact updated

-- The first exchange removes the signing permission. The flag stays
-- set even if that caller later rejects its transcript.
def nonceGuard (u : Loc) (permission : IProp GF) : IProp GF :=
  iprop(∃ used : Bool, ownBool u (DFrac.own 1) used ∗ if used then True else permission)

omit package_sem in
theorem nonce_guard_init (u : Loc) (permission : IProp GF) :
    ownBool u (DFrac.own 1) false ∗ permission ⊢ |={⊤}=> inv nroot (nonceGuard u permission) := by
  iintro ⟨flag,token⟩
  iapply inv_alloc
  inext
  unfold nonceGuard
  iexists false
  simp only [Bool.false_eq_true,ite_false]
  iframe

theorem wp_claim_nonce (u : Loc) (permission : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ inv nroot (nonceGuard u permission) }}
      (App (Val (u @!! go.GoType.PointerType sync.atomic.Bool'.ty @!! go!"Swap"))
        (Val #true))
    {{ (used : Bool), RET #used; if used then True else permission }} := by
  iintro %Φ ⟨#pkg,#gate⟩ post
  iapply wp_nonce_swap $$ pkg
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ gate with ⟨body,close⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro mask
  inext
  iunfold nonceGuard at body
  icases body with ⟨%prior,flag,token⟩
  iexists prior
  iframe flag
  iintro updated
  imod mask with -
  imod close $$ [updated] with -
  · inext
    unfold nonceGuard
    iexists true
    simp only [ite_true]
    iframe
  imodintro
  iapply post
  iexact token

end
end Perennial
