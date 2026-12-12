import DecodeLoop

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521.Spec

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

-- The subtraction need not preserve the difference. Its borrow bit
-- alone distinguishes the canonical inputs, including zero.
private theorem noBorrow (xs : List w64) (len : xs.length = 9) :
    (Limbs.sub xs orderWords.arr (W64 0)).2 = W64 0 ↔ n ≤ Limbs.valOf xs := by
  obtain ⟨size,eq⟩ := Limbs.sub_eq xs orderWords.arr (W64 0)
    (by rw [len]; rfl) (by decide)
  have bound := Limbs.bound (Limbs.sub xs orderWords.arr (W64 0)).1
  rw [size,len] at bound
  have order : Limbs.valOf orderWords.arr = n := parameter_values.2.1
  rw [len,order,show (W64 0).toNat = 0 by decide] at eq
  unfold P521.W at eq bound
  rw [← BitVec.toNat_inj,show (W64 0).toNat = 0 by decide]
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]
variable [go.IsStrictlyComparable field.ty field]

theorem wp_parseScalar (bs : List w8) (len : bs.length = 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! parseScalar)) (Val #(array.mk 66 bs)))
    {{ (r : GoArray w64 9) (ok : Bool), RET (PairV #r #ok);
      ⌜Parsed (wideValue bs) n r ok⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_decode bs len as %r %ok %parsed
  have size : r.arr.length = 9 := by
    unfold Parsed at parsed
    split at parsed
    · exact parsed.2.1
    · rw [parsed.2]; rfl
  wp_apply wp_order
  wp_method_call
  wp_auto
  rw [show orderWords = array.mk 9 orderWords.arr by rfl]
  obtain ⟨xs⟩ := r
  wp_apply wp_scalar_minus xs orderWords.arr size (by rfl)
  unfold Parsed at parsed
  split at parsed
  · obtain ⟨rfl,_,value⟩ := parsed
    change Limbs.valOf xs = wideValue bs at value
    wp_auto
    wp_if_destruct
    · have large := (noBorrow xs size).mp Hif
      rw [value] at large
      iapply HΦ
      ipureintro
      rw [Parsed,ite_eq_right (Nat.not_lt.mpr large)]
      exact ⟨rfl,rfl⟩
    · have small := Nat.lt_of_not_ge (mt (noBorrow xs size).mpr Hif)
      rw [value] at small
      iapply HΦ
      ipureintro
      rw [Parsed,ite_eq_left small]
      exact ⟨rfl,size,value⟩
  · obtain ⟨rfl,_⟩ := parsed
    have order : n < P521.p := by decide
    have invalid : ¬wideValue bs < n := by omega
    wp_auto
    iapply HΦ
    ipureintro
    rw [Parsed,ite_eq_right invalid]
    exact ⟨rfl,rfl⟩

theorem wp_ValidScalar (bs : List w8) (len : bs.length = 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! ValidScalar)) (Val #(array.mk 66 bs)))
    {{ RET #(decide (wideValue bs < n)); True }} := by
  wp_start
  wp_auto
  wp_apply wp_parseScalar bs len as %r %ok %parsed
  have result : ok = decide (wideValue bs < n) := by
    unfold Parsed at parsed
    split at parsed <;> simp_all
  rw [result]
  wp_end

-- Both operands are parsed before the Go code tests either flag.
-- Failure returns an all-zero buffer. Success returns the full
-- 66-byte encoding, including leading zeroes.
theorem wp_AddScalars (a b : List w8) (ha : a.length = 66) (hb : b.length = 66) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (Val (@! AddScalars)) (Val #(array.mk 66 a))) (Val #(array.mk 66 b)))
    {{ (out : GoArray w8 66) (ok : Bool), RET (PairV #out #ok);
      ⌜if wideValue a < n ∧ wideValue b < n then ok = true ∧
          (out.arr.map UInt8.ofBitVec).toArray = be 66 ((wideValue a + wideValue b)%n)
        else ok = false ∧ out = zero_val (GoArray w8 66)⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_parseScalar a ha as %x %ok %px
  wp_apply wp_parseScalar b hb as %y %valid %py
  unfold Parsed at px py
  split at px
  · rename_i ax
    obtain ⟨rfl,lx,vx⟩ := px
    split at py
    · rename_i by'
      obtain ⟨rfl,ly,vy⟩ := py
      obtain ⟨xs⟩ := x
      obtain ⟨ys⟩ := y
      change Limbs.valOf xs = wideValue a at vx
      change Limbs.valOf ys = wideValue b at vy
      have sum : Limbs.valOf xs + Limbs.valOf ys < 2*n := by omega
      wp_auto
      wp_method_call
      wp_auto
      wp_apply wp_scalar_add xs ys lx ly sum as %h
      wp_apply wp_scalar_bytes _ h.1
      iapply HΦ
      ipureintro
      rw [ite_eq_left ⟨ax,by'⟩]
      refine ⟨rfl,?_⟩
      rw [bigBytes_eq _ h.1]
      change be 66 (Limbs.valOf (Limbs.scalarAdd xs ys)) = _
      rw [h.2,vx,vy]
    · obtain ⟨rfl,_⟩ := py
      wp_auto
      iapply HΦ
      ipureintro
      rw [ite_eq_right (by omega)]
      exact ⟨rfl,rfl⟩
  · obtain ⟨rfl,_⟩ := px
    wp_auto
    iapply HΦ
    ipureintro
    rw [ite_eq_right (by omega)]
    exact ⟨rfl,rfl⟩

end
end Perennial
