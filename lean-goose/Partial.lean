import ScalarMul

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521.Spec Limbs

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 2048

def CanonicalScalar (x : GoArray w64 9) : Prop :=
  x.arr.length = 9 ∧ decodeWords x < n

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

-- The packed profile uses the original nonce scalars and signer weight.
theorem wp_partial (a b d w : GoArray w64 9) (t : round)
    (ha : CanonicalScalar a) (hb : CanonicalScalar b)
    (hd : CanonicalScalar d) (hw : CanonicalScalar w)
    (hc : CanonicalScalar t.b') (he : CanonicalScalar t.e') :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (App (App (App (Val (@! «partial»)) (Val #a)) (Val #b))
        (Val #d)) (Val #w)) (Val #t))
    {{ (z : GoArray w64 9), RET #z; ⌜CanonicalScalar z ∧
        decodeWords z = response
          ((decodeWords a + decodeWords t.b' * decodeWords b) % n)
          (decodeWords t.e') (decodeWords w * decodeWords d)⌝ }} := by
  wp_start
  wp_auto
  iStructNamed t
  wp_method_call
  wp_auto
  wp_apply wp_scalar_mul t.b'.arr b.arr hc.1 hb.1 hc.2 hb.2 as %v %hv
  have vlt : valOf v.arr < n := by
    change decodeWords v < n
    rw [hv.2]
    exact Nat.mod_lt _ (by decide)
  have alt : valOf a.arr < n := ha.2
  wp_method_call
  wp_auto
  wp_apply wp_scalar_add a.arr v.arr ha.1 hv.1 (by omega) as %hk
  let k := scalarAdd a.arr v.arr
  have klt : valOf k < n := by
    unfold k
    rw [hk.2]
    exact Nat.mod_lt _ (by decide)
  wp_method_call
  wp_auto
  wp_apply wp_scalar_mul t.e'.arr w.arr he.1 hw.1 he.2 hw.2 as %u %hu

  have ult : decodeWords u < n := by rw [hu.2]; exact Nat.mod_lt _ (by decide)
  wp_apply wp_scalar_mul u.arr d.arr hu.1 hd.1 ult hd.2 as %q %hq
  have qlt : valOf q.arr < n := by
    change decodeWords q < n
    rw [hq.2]
    exact Nat.mod_lt _ (by decide)

  wp_method_call
  wp_auto
  wp_apply wp_scalar_add k q.arr hk.1 hq.1 (by omega) as %hz
  iapply HΦ
  ipureintro
  -- Remove intermediate reductions only after showing each Go operand
  -- was canonical at the call that consumed it.
  have nonce : valOf k = (decodeWords a + decodeWords t.b' * decodeWords b) % n := by
    unfold k
    rw [hk.2]
    change (decodeWords a + decodeWords v) % n = _
    rw [hv.2,Nat.add_mod_mod]
    rfl
  have term : decodeWords q = decodeWords t.e' * (decodeWords w * decodeWords d) % n := by
    rw [hq.2]
    change (decodeWords u * decodeWords d) % n = _
    rw [hu.2,Nat.mod_mul_mod,Nat.mul_assoc]
    rfl
  refine ⟨⟨hz.1,?_⟩,?_⟩
  · change valOf (scalarAdd k q.arr) < n
    rw [hz.2]
    exact Nat.mod_lt _ (by decide)
  · change valOf (scalarAdd k q.arr) = _
    rw [hz.2,nonce]
    have vq : valOf q.arr = _ := term
    rw [vq,Nat.add_mod_mod]
    rfl

end
end Perennial
