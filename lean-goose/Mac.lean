import Correction
import Perennial.Proof.math.bits.Mul64

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

-- Add64 computes the carry from the top bit of this expression.
def carry64 (x y c : w64) :=
  ((x &&& y) ||| ((x ||| y) &&& ~~~(x+y+c))) >>> W64 63

private theorem topBit (a : w64) : (a >>> W64 63).toNat = if a.msb then 1 else 0 := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (W64 63).toNat = 63 by decide, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  have := a.isLt
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem carry64_nat (x y c : w64) (hc : c.toNat ≤ 1) :
    (carry64 x y c).toNat = (x.toNat+y.toNat+c.toNat)/2^64 := by
  have hx := x.isLt
  have hy := y.isLt
  rw [carry64, topBit, BitVec.msb_or, BitVec.msb_and, BitVec.msb_and,
    BitVec.msb_or, BitVec.msb_not]
  simp only [BitVec.msb_eq_decide, BitVec.toNat_add]
  split <;> rename_i h <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_eq_eq_not, Bool.not_true] at h <;> omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_add64 (x y c : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.bits }}
      (App (App (App (Val (@! math.bits.Add64)) (Val #x)) (Val #y)) (Val #c))
    {{ RET (PairV #(x+y+c) #(carry64 x y c)); True }} := by
  wp_start
  wp_auto
  unfold carry64
  wp_end

theorem wp_mac (a b t c : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (App (App (App (Val (@! mac)) (Val #a)) (Val #b)) (Val #t)) (Val #c))
    {{ (hi lo : w64), RET (PairV #hi #lo);
       ⌜lo.toNat + 2^64 * hi.toNat = a.toNat*b.toNat+t.toNat+c.toNat⌝ }} := by
  wp_start
  wp_auto
  wp_apply math.bits.Mul64.wp_proof
  wp_apply wp_add64
  wp_apply wp_add64
  iapply HΦ
  ipureintro
  have bound := P521.mac_bound _ _ _ _ a.isLt b.isLt t.isLt c.isLt
  unfold P521.W at bound
  have high : (W64 (uint.Z a * uint.Z b / 2^64)).toNat = a.toNat*b.toNat/2^64 := by
    simp only [uint.Z, W64, BitVec.toNat_ofInt]
    rw [← Int.natCast_mul]
    generalize a.toNat*b.toNat = product at *
    omega
  simp only [BitVec.toNat_add]
  rw [carry64_nat _ _ (W64 0) (by decide), carry64_nat _ _ (W64 0) (by decide)]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, high, show (W64 0).toNat = 0 by decide]
  generalize a.toNat*b.toNat = product at *
  omega

end
end Perennial

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def borrow64 (x y c : w64) :=
  ((~~~x &&& y) ||| (~~~(x ^^^ y) &&& (x-y-c))) >>> W64 63

theorem borrow64_nat (x y c : w64) (hc : c.toNat ≤ 1) :
    (x-y-c).toNat + y.toNat + c.toNat = x.toNat + 2^64 * (borrow64 x y c).toNat := by
  have hx := x.isLt
  have hy := y.isLt
  rw [borrow64, topBit, BitVec.msb_or, BitVec.msb_and, BitVec.msb_and,
    BitVec.msb_not, BitVec.msb_not, BitVec.msb_xor]
  cases ax : x.msb <;> cases ay : y.msb <;> cases az : (x-y-c).msb <;>
    simp only [BitVec.msb_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not,
      BitVec.toNat_sub] at ax ay az ⊢ <;>
    simp <;> omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : math.bits.Assumptions]

theorem wp_sub64 (x y c : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.bits }}
      (App (App (App (Val (@! math.bits.Sub64)) (Val #x)) (Val #y)) (Val #c))
    {{ RET (PairV #(x-y-c) #(borrow64 x y c)); True }} := by
  wp_start
  wp_auto
  unfold borrow64
  wp_end

end
end Perennial
