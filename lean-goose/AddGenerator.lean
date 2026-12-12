import ParsePoint
import Compressed
import PointAdd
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
variable [go.IsStrictlyComparable field.ty field]

-- The tag has already been adjusted by subtracting the compressed prefix.
def CanLift (x parity : Nat) : Prop :=
  x < p ∧ parity ≤ 1 ∧ rootValue x * rootValue x % p = rhsValue x

instance (x parity : Nat) : Decidable (CanLift x parity) := by
  unfold CanLift
  infer_instance

def liftTriple (x parity : Nat) : Triple :=
  let y := rootValue x
  ⟨x, if y%2 = parity then y else (p-y)%p, 1⟩

-- Both inputs are parsed before Go tests either success flag.
theorem wp_addGenerator (tag : w8) (xs ts : List w8)
    (lx : xs.length = 66) (lt : ts.length = 66)
    (convert66 : SliceArraySpec (GF := GF) 66) :
    {{ curveReady (GF := GF) }}
      (App (App (Val (@! AddGenerator)) (Val #(array.mk 67 (tag :: xs)))) (Val #(array.mk 66 ts)))
    {{ (out : GoArray w8 67) (ok : Bool), RET (PairV #out #ok);
      ⌜if CanLift (wideValue xs) (tag-W8 2).toNat ∧ wideValue ts < n then
        Compressed ((liftTriple (wideValue xs) (tag-W8 2).toNat).sum
          (Triple.accumulate (wideValue ts) 105)) out ok
      else ok = false ∧ out = zero_val (GoArray w8 67)⌝ }} := by
  wp_start as #ready
  ihave #pkg : isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve $$ []
  · iunfold curveReady at ready
    icases ready with ⟨pkg,_⟩
    iexact pkg
  wp_auto
  wp_apply wp_parsePoint tag xs lx convert66 as %q %ok %pointResult
  wp_apply wp_parseScalar ts lt as %k %valid %scalarResult
  simp only [Lifted] at pointResult
  unfold Parsed at scalarResult
  split at pointResult
  · rename_i good
    obtain ⟨rfl,enc⟩ := pointResult
    split at scalarResult
    · rename_i small
      obtain ⟨rfl,size,value⟩ := scalarResult
      wp_auto
      obtain ⟨ks⟩ := k
      wp_apply wp_mulBase_ready ks size $$ ready as %t %ht
      wp_method_call
      wp_auto
      wp_apply wp_point_add q t _ _ enc ht as %sum %hs
      wp_apply wp_compressed sum _ hs as %out %success %result
      iapply HΦ
      ipureintro
      rw [ite_eq_left ⟨good,small⟩,← value]
      exact result
    · rename_i large
      obtain ⟨rfl,_⟩ := scalarResult
      wp_auto
      iapply HΦ
      ipureintro
      rw [ite_eq_right (fun h => large h.2)]
      exact ⟨rfl,rfl⟩
  · rename_i bad
    obtain ⟨rfl,_⟩ := pointResult
    wp_auto
    iapply HΦ
    ipureintro
    rw [ite_eq_right (fun h => bad h.1)]
    exact ⟨rfl,rfl⟩

end
end Perennial
