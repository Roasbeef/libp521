import Mac
import Spec

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

def primeWords : GoArray w64 9 :=
  array.mk 9 (List.replicate 8 (W64 18446744073709551615) ++ [W64 511])

def orderWords : GoArray w64 9 :=
  array.mk 9 [W64 13506215149420700681, W64 4302566813442262958, W64 9208736750959699408,
    W64 5874531763869423211, W64 18446744073709551610, W64 18446744073709551615,
    W64 18446744073709551615, W64 18446744073709551615, W64 511]

def bWords : GoArray w64 9 :=
  array.mk 9 [W64 17241221745651760896, W64 3851667882566759665, W64 1608559935907544839,
    W64 6204052985702421371, W64 13309414057048082913, W64 11734817516813489651,
    W64 10563792850091589870, W64 10754236788854528543, W64 81]

def gxWords : GoArray w64 9 :=
  array.mk 9 [W64 17977945514697932134, W64 3695401138005885595, W64 18311004035940853982,
    W64 11622487132578732328, W64 17881735149126499770, W64 11269274249489003809,
    W64 11402774946092790850, W64 9623636836853541325, W64 198]

def gyWords : GoArray w64 9 :=
  array.mk 9 [W64 9853476271941576272, W64 3836064706166178368, W64 14218067438623065953,
    W64 10947813747232876096, W64 1706790690937005612, W64 11021790744852251752,
    W64 6668247425720589273, W64 4118940400423256068, W64 280]

def decodeWords (a : GoArray w64 9) : Nat := P521.value (a.arr.map BitVec.toNat)

set_option exponentiation.threshold 2048 in
theorem parameter_values :
    decodeWords primeWords = P521.p ∧ decodeWords orderWords = P521.Spec.n ∧
    decodeWords gxWords = P521.Spec.G.x ∧ decodeWords gyWords = P521.Spec.G.y ∧
    decodeWords bWords = P521.Spec.coeffB := by decide +kernel

macro "normalizeWords" : tactic => `(tactic|
  simp only [Int.reduceAdd, List.replicate_succ, List.replicate_zero,
    List.set_cons_zero, List.set_cons_succ,
    show sint.nat (W64 1) = 1 by decide,
    show sint.nat (W64 2) = 2 by decide,
    show sint.nat (W64 3) = 3 by decide,
    show sint.nat (W64 4) = 4 by decide,
    show sint.nat (W64 5) = 5 by decide,
    show sint.nat (W64 6) = 6 by decide,
    show sint.nat (W64 7) = 7 by decide,
    show sint.nat (W64 8) = 8 by decide])

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]


theorem wp_prime :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! prime)) (Val #()))
    {{ RET #primeWords; True }} := by
  wp_start
  wp_auto
  simp only [primeWords, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
  normalizeWords
  wp_end

theorem wp_order :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! order)) (Val #()))
    {{ RET #orderWords; True }} := by
  wp_start
  wp_auto
  simp only [orderWords, show ~~~(W64 0) = W64 18446744073709551615 by decide]
  normalizeWords
  wp_end

theorem wp_curveB :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! curveB)) (Val #()))
    {{ RET #bWords; True }} := by
  wp_start
  wp_auto
  simp only [bWords]
  normalizeWords
  wp_end

theorem wp_basePoint :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! basePoint)) (Val #()))
    {{ RET #(point.mk gxWords gyWords (array.mk 9 ((List.replicate 9 (zero_val w64)).set 0 (W64 1)))); True }} := by
  wp_start
  wp_auto
  simp only [gxWords, gyWords]
  normalizeWords
  wp_end

theorem wp_infinity :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (@! infinity)) (Val #()))
    {{ RET #(point.mk (zero_val field) (array.mk 9 ((List.replicate 9 (zero_val w64)).set 0 (W64 1))) (zero_val field)); True }} := by
  wp_start
  wp_auto
  wp_end

-- Reading the cached x coordinate preserves the exact 66 wire bytes.
theorem wp_group_key (g : SigningGroup) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (g @!! SigningGroup.ty @!! go!"Key")) (Val #()))
    {{ RET #(g.pk'); True }} := by
  wp_start
  wp_auto
  wp_end

-- Perennial supplies word equality. Array equality is an explicit premise.
theorem wp_isInfinity (p : point) [go.IsStrictlyComparable field.ty field] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (p @!! point.ty @!! go!"isInfinity")) (Val #()))
    {{ RET #(decide (p.z' = zero_val field)); True }} := by
  haveI := go.tagged_steps _ _ _ _ (go.is_strictly_comparable (t := field.ty) (V := field) p.z' (zero_val field))
  wp_start
  wp_auto
  wp_end

end
end Perennial
