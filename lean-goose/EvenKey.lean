import Compressed
import ParseScalar
import Initialize

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve
open P521 P521.Spec

set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

def EvenResult (d : Nat) (z : GoArray w64 9) (x : GoArray w8 66) : Prop :=
  let q := Triple.accumulate d 105
  let ax := q.x * q.z^(p-2) % p
  let ay := q.y * q.z^(p-2) % p
  z.arr.length = 9 ∧ decodeWords z = signed d ay ∧
    (x.arr.map UInt8.ofBitVec).toArray = be 66 ax

theorem wp_evenKey (ds : List w64) (size : ds.length = 9) (small : Limbs.valOf ds < n) :
    {{ curveReady (GF := GF) }}
      (App (Val (@! evenKey)) (Val #(array.mk 9 ds)))
    {{ (z : GoArray w64 9) (x : GoArray w8 66), RET (PairV #z #x);
      ⌜EvenResult (Limbs.valOf ds) z x⌝ }} := by
  wp_start as #ready
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_mulBase_ready ds size $$ ready as %q %hq
  obtain ⟨hx,hy,hz⟩ := hq
  obtain ⟨⟨xs⟩,⟨ys⟩,⟨zs⟩⟩ := q
  wp_apply wp_point_affine xs ys zs hx.len hy.len hz.len hx.small hy.small hz.small
    as %xv %yv %values
  obtain ⟨xl,yl,xval,yval⟩ := values
  obtain ⟨xw⟩ := xv
  obtain ⟨yw⟩ := yv
  wp_method_call
  wp_auto
  wp_apply wp_scalar_neg ds size small as %neg
  wp_apply readWord y_ptr _ yw (by decide) $$ y as y

  -- Negation changes the representative of d without changing x.
  let bit := yw[0]?.getD (W64 0) &&& W64 1
  have bits : bit = 0 ∨ bit = 1 := by
    have bound : bit.toNat < 2 := by
      simp only [bit, BitVec.toNat_and,show (W64 1).toNat = 2^1-1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    have cases : bit.toNat = 0 ∨ bit.toNat = 1 := by omega
    rcases cases with h|h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  wp_method_call
  wp_auto
  wp_apply wp_scalar_choose ds _ bit size neg.1 bits
  wp_method_call
  wp_auto
  wp_apply wp_field_bytes xw xl
  iapply HΦ
  ipureintro
  let q := Triple.accumulate (Limbs.valOf ds) 105
  have ex : Limbs.valOf xs = q.x := hx.eq
  have ey : Limbs.valOf ys = q.y := hy.eq
  have ez : Limbs.valOf zs = q.z := hz.eq
  rw [ex,ez] at xval
  rw [ey,ez] at yval
  have low : (W8 (uint.Z bit)).toNat = (q.y * q.z^(p-2)%p)%2 :=
    lowBit _ _ (Encodes.mod _ _ ⟨yl,yval⟩)
  refine ⟨?_,?_,?_⟩
  · split
    · exact size
    · exact neg.1
  · change Limbs.valOf (if bit = 0 then ds else Limbs.scalarNeg ds) =
      signed (Limbs.valOf ds) (q.y * q.z^(p-2)%p)
    rw [signed,← low]
    rcases bits with h|h <;> rw [h]
    · rfl
    · exact neg.2
  · exact (bigBytes_eq xw xl).trans (congrArg (be 66) xval)

end
end Perennial
