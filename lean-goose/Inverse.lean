import FieldMul
import Squares

namespace Perennial
noncomputable section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.roasbeef.libp521.internal.curve

set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

open P521 Limbs

private theorem appendPower (x a b e f k : Nat)
    (ha : a = x^e%p) (hb : b = x^f%p) :
    (a^(2^k)%p * b)%p = x^(e*2^k+f)%p := by
  rw [ha,hb,Nat.pow_add,Nat.pow_mul,← Nat.pow_mod,Nat.mod_mul_mod,Nat.mul_mod_mod]

private theorem appendOnes (x a b j k : Nat)
    (ha : a = x^(2^j-1)%p) (hb : b = x^(2^k-1)%p) :
    (a^(2^k)%p * b)%p = x^(2^(j+k)-1)%p := by
  rw [appendPower _ _ _ _ _ _ ha hb,Nat.pow_add 2 j k,Nat.sub_mul,Nat.one_mul]
  have h := Nat.mul_le_mul_right (2^k) (show 1 ≤ 2^j from Nat.two_pow_pos _)
  rw [Nat.one_mul] at h
  have := Nat.two_pow_pos k
  rw [show 2^j * 2^k - 2^k + (2^k-1) = 2^j * 2^k - 1 by omega]

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [package_sem : github_com.roasbeef.libp521.internal.curve.Assumptions]

theorem wp_field_inverse (a : List w64) (ha : a.length = 9) (hx : valOf a < p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (array.mk 9 a @!! field.ty @!! go!"inverse")) (Val #()))
    {{ (r : GoArray w64 9), RET #r; ⌜r.arr.length = 9 ∧
        decodeWords r = (valOf a)^(p-2)%p⌝ }} := by
  wp_start
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_field_square a ha hx as %q %hq
  obtain ⟨u⟩ := q
  obtain ⟨lu,eu⟩ := hq
  change valOf u = _ at eu
  wp_apply wp_field_mul u a lu ha (eu ▸ Nat.mod_lt _ (by decide)) hx as %r2 %hr2
  obtain ⟨a2⟩ := r2
  obtain ⟨l2,e2⟩ := hr2
  change valOf a2 = _ at e2
  have h2 : valOf a2 < p := e2 ▸ Nat.mod_lt _ (by decide)
  have seed : valOf a = (valOf a)^(2^1-1)%p := by
    rw [show 2^1-1 = 1 by decide,Nat.pow_one,Nat.mod_eq_of_lt hx]
  have pow2 : valOf a2 = (valOf a)^(2^2-1)%p := by
    rw [e2,eu,← Nat.pow_two]
    exact appendOnes _ _ _ 1 1 seed seed
  wp_method_call
  wp_auto
  wp_apply wp_field_squares a2 2 l2 h2 (by decide) as %q4 %hq4
  obtain ⟨v⟩ := q4
  obtain ⟨lv,ev⟩ := hq4
  change valOf v = _ at ev
  wp_apply wp_field_mul v a2 lv l2 (ev ▸ Nat.mod_lt _ (by decide)) h2 as %r4 %hr4
  obtain ⟨a4⟩ := r4
  obtain ⟨l4,e4⟩ := hr4
  change valOf a4 = _ at e4
  have h4 : valOf a4 < p := e4 ▸ Nat.mod_lt _ (by decide)
  have pow4 : valOf a4 = (valOf a)^(2^4-1)%p := by
    rw [e4,ev]
    exact appendOnes _ _ _ 2 2 pow2 pow2

  -- Each iteration appends the current run of ones to itself.
  ihave HI : (∃ (k : Nat) (zs : List w64),
      "%Hk" ∷ ⌜(k = 4 ∨ k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 ∨ k = 128 ∨
        k = 256 ∨ k = 512) ∧ zs.length = 9 ∧ valOf zs = (valOf a)^(2^k-1)%p⌝ ∗
      "n" ∷ n_ptr ↦ W64 k ∗
      "z" ∷ z_ptr ↦ array.mk 9 zs) $$ [n z]
  · iexists 4,a4
    iframe
    ipureintro
    exact ⟨Or.inl rfl,l4,pow4⟩
  wp_for HI
  obtain ⟨range,lz,ez⟩ := Hk
  have hz : valOf zs < p := ez ▸ Nat.mod_lt _ (by decide)
  have max : k ≤ 512 := by omega
  wp_if_destruct
  · have lt : k < 512 := by word
    wp_method_call
    wp_auto
    wp_apply wp_field_squares zs k lz hz (by omega) as %q %hq
    obtain ⟨sq⟩ := q
    obtain ⟨ls,es⟩ := hq
    change valOf sq = _ at es
    wp_apply wp_field_mul sq zs ls lz (es ▸ Nat.mod_lt _ (by decide)) hz as %r %hr
    obtain ⟨rs⟩ := r
    obtain ⟨lr,er⟩ := hr
    change valOf rs = _ at er
    wp_for_post
    iframe
    iexists (k+k),rs
    rw [show W64 (k : Int) * W64 2 = W64 ((k+k : Nat) : Int) by word]
    iframe
    ipureintro
    refine ⟨by omega,lr,?_⟩
    rw [er,es]
    exact appendOnes _ _ _ k k ez ez
  · have done : k = 512 := by word
    subst k

    -- Append four, two and one ones, then the final two bits 01.
    wp_method_call
    wp_auto
    wp_apply wp_field_squares zs 4 lz hz (by decide) as %q516 %hq516
    obtain ⟨s516⟩ := q516
    obtain ⟨ls516,es516⟩ := hq516
    change valOf s516 = _ at es516
    wp_apply wp_field_mul s516 a4 ls516 l4 (es516 ▸ Nat.mod_lt _ (by decide)) h4 as %r516 %hr516
    obtain ⟨v516⟩ := r516
    obtain ⟨l516,res516⟩ := hr516
    change valOf v516 = _ at res516
    have h516 : valOf v516 < p := res516 ▸ Nat.mod_lt _ (by decide)
    have e516 : valOf v516 = (valOf a)^(2^516-1)%p := by
      rw [res516,es516]
      rw [appendOnes (valOf a) (valOf zs) (valOf a4) 512 4 ez pow4,show 512+4 = 516 by decide]

    wp_method_call
    wp_auto
    wp_apply wp_field_squares v516 2 l516 h516 (by decide) as %q518 %hq518
    obtain ⟨s518⟩ := q518
    obtain ⟨ls518,es518⟩ := hq518
    change valOf s518 = _ at es518
    wp_apply wp_field_mul s518 a2 ls518 l2 (es518 ▸ Nat.mod_lt _ (by decide)) h2 as %r518 %hr518
    obtain ⟨v518⟩ := r518
    obtain ⟨l518,res518⟩ := hr518
    change valOf v518 = _ at res518
    have h518 : valOf v518 < p := res518 ▸ Nat.mod_lt _ (by decide)
    have e518 : valOf v518 = (valOf a)^(2^518-1)%p := by
      rw [res518,es518]
      rw [appendOnes (valOf a) (valOf v516) (valOf a2) 516 2 e516 pow2,show 516+2 = 518 by decide]

    wp_method_call
    wp_auto
    wp_apply wp_field_square v518 l518 h518 as %q519 %hq519
    obtain ⟨s519⟩ := q519
    obtain ⟨ls519,es519⟩ := hq519
    change valOf s519 = _ at es519
    wp_apply wp_field_mul s519 a ls519 ha (es519 ▸ Nat.mod_lt _ (by decide)) hx as %r519 %hr519
    obtain ⟨v519⟩ := r519
    obtain ⟨l519,res519⟩ := hr519
    change valOf v519 = _ at res519
    have h519 : valOf v519 < p := res519 ▸ Nat.mod_lt _ (by decide)
    have e519 : valOf v519 = (valOf a)^(2^519-1)%p := by
      rw [res519,es519,← Nat.pow_two]
      rw [appendOnes (valOf a) (valOf v518) (valOf a) 518 1 e518 seed,show 518+1 = 519 by decide]

    wp_method_call
    wp_auto
    wp_apply wp_field_squares v519 2 l519 h519 (by decide) as %q521 %hq521
    obtain ⟨s521⟩ := q521
    obtain ⟨ls521,es521⟩ := hq521
    change valOf s521 = _ at es521
    wp_apply wp_field_mul s521 a ls521 ha (es521 ▸ Nat.mod_lt _ (by decide)) hx as %r521 %hr521
    obtain ⟨v521⟩ := r521
    obtain ⟨l521,res521⟩ := hr521
    change valOf v521 = _ at res521
    iapply HΦ
    ipureintro
    refine ⟨l521,?_⟩
    change valOf v521 = _
    rw [res521,es521,appendPower (valOf a) (valOf v519) (valOf a) (2^519-1) (2^1-1) 2 e519 seed,
      show (2^519-1)*2^2+(2^1-1) = p-2 by decide]

-- The Go method applies one inverse to both coordinates. At Z = 0
-- the same exponentiation maps both outputs to zero.
theorem wp_point_affine (x y z : List w64)
    (lx : x.length = 9) (ly : y.length = 9) (lz : z.length = 9)
    (hx : valOf x < p) (hy : valOf y < p) (hz : valOf z < p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.roasbeef.libp521.internal.curve }}
      (App (Val (point.mk (array.mk 9 x) (array.mk 9 y) (array.mk 9 z)
        @!! point.ty @!! go!"affine")) (Val #()))
    {{ (u v : GoArray w64 9), RET (PairV #u #v); ⌜u.arr.length = 9 ∧ v.arr.length = 9 ∧
        decodeWords u = valOf x * (valOf z)^(p-2)%p ∧
        decodeWords v = valOf y * (valOf z)^(p-2)%p⌝ }} := by
  wp_start
  wp_auto
  iStructNamed p
  wp_method_call
  wp_auto
  wp_apply wp_field_inverse z lz hz as %inv %hi
  obtain ⟨iv⟩ := inv
  obtain ⟨li,ei⟩ := hi
  change valOf iv = _ at ei
  have small : valOf iv < p := ei ▸ Nat.mod_lt _ (by decide)
  wp_method_call
  wp_auto
  wp_apply wp_field_mul x iv lx li hx small as %u %hu
  wp_method_call
  wp_auto
  wp_apply wp_field_mul y iv ly li hy small as %v %hv
  iapply HΦ
  ipureintro
  rw [ei,Nat.mul_mod_mod] at hu hv
  exact ⟨hu.1,hv.1,hu.2,hv.2⟩

end
end Perennial
