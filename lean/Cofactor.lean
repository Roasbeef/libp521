import Complete
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace P521.Spec
open WeierstrassCurve.Affine

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

-- Work modulo X^3 - 3X + b. A hypothetical root gives an evaluation map.
@[ext] structure Quad where
  a : K
  c : K
  d : K

def Quad.eval (q : Quad) (x : K) := q.a + q.c*x + q.d*x^2

def Quad.mul (q r : Quad) : Quad :=
  let e := q.c*r.d + q.d*r.c
  let f := q.d*r.d
  ⟨q.a*r.a - curve.a₆*e,
   q.a*r.c+q.c*r.a+3*e-curve.a₆*f,
   q.c*r.c+q.a*r.d+q.d*r.a+3*f⟩

theorem eval_mul (q r : Quad) (x : K) (h : x^3 = 3*x-curve.a₆) :
    (q.mul r).eval x = q.eval x * r.eval x := by
  simp only [Quad.eval, Quad.mul]
  grind

def frob : Nat → Quad
  | 0 => ⟨0,1,0⟩
  | k+1 => let a := frob k; a.mul a

theorem eval_frob (x : K) (h : x^3 = 3*x-curve.a₆) (k : Nat) :
    (frob k).eval x = x^(2^k) := by
  induction k with
  | zero => simp [frob, Quad.eval]
  | succ k ih =>
    rw [frob,eval_mul _ _ _ h,ih,pow_succ,pow_mul,sq]

def diff : Quad := ⟨(frob 521).a,(frob 521).c,(frob 521).d-1⟩

-- Multiplication by this polynomial certifies that the difference is a unit.
def witness : Quad := ⟨
  882942606624330161329921902585643632651826686990298774262602705848140717885907425193574400615154932941830915462454573267285570934889548278828840588484708999,
  3919380404691066388712376322317341026252002696138380915147944189379687824774581460974855590730258562532022938584569429027963361353339635641909491533809725330,
  2858166942988259027162780374528951156257298708541167102468720676301021958080799632529811406897232328413768295414092950053936421762833832354635525001785944052⟩

theorem unit_check : diff.mul witness = ⟨1,0,0⟩ := by
  apply Quad.ext <;> decide +kernel

theorem no_root (x : K) : x^3 ≠ 3*x-curve.a₆ := by
  intro h
  have hz : diff.eval x = 0 := by
    have he : x^(2^521) = x^2 := by
      rw [show 2^521 = modulus+1 by decide, pow_succ, ZMod.pow_card, sq]
    have he' := (eval_frob x h 521).trans he
    simp only [diff, Quad.eval] at *
    grind
  have he := eval_mul diff witness x h
  rw [unit_check,hz] at he
  simp [Quad.eval] at he
end P521.Spec

namespace P521.Spec
open WeierstrassCurve.Affine

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem no_vertical_tangent {x y : K} (h : curve.Nonsingular x y) : y ≠ -y := by
  intro e
  have hy : y = 0 := by
    have hy' : 2*y = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e
    exact (mul_eq_zero.mp hy').resolve_left (by decide)
  have eq := cubic h
  rw [hy] at eq
  apply no_root x
  linear_combination -eq

-- For each x there are at most two possible y values. The bit indicates
-- which of y and -y has the smaller canonical representative.
def encode : curve.Point → Option (K × Bool)
  | .zero => none
  | .some x y _ => some (x,decide (y.val < (-y).val))

theorem encode_inj : Function.Injective encode := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,j⟩) eq <;> simp only [encode] at eq
  · rfl
  · cases eq
  · cases eq
  · obtain ⟨rfl,parity⟩ := Prod.mk.inj (Option.some.inj eq)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((cubic h).trans (cubic j).symm) with e | e
    · subst v
      rfl
    · have hv : v = -y := by rw [e, neg_neg]
      subst v
      rw [neg_neg] at parity
      have ne : y.val ≠ (-y).val := fun he => no_vertical_tangent h (ZMod.val_injective _ he)
      simp only [decide_eq_decide] at parity
      omega

instance finitePoints : Finite curve.Point := Finite.of_injective _ encode_inj

theorem cofactor_one : Nat.card curve.Point = n := by
  let _ := Fintype.ofFinite curve.Point
  rw [Nat.card_eq_fintype_card]
  have upper := Fintype.card_le_of_injective encode encode_inj
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, show Fintype.card K = modulus from ZMod.card modulus] at upper
  have odd : ¬ 2 ∣ Fintype.card curve.Point := by
    intro h
    obtain ⟨q,hq⟩ := exists_prime_addOrderOf_dvd_card 2 h
    obtain ⟨hd,hne⟩ := addOrderOf_eq_prime_iff.mp hq
    rw [two_smul] at hd
    cases q with
    | zero => exact hne rfl
    | some x y hy =>
      rw [Point.add_some (fun he => no_vertical_tangent hy (by simpa only [neg_y] using he.2))] at hd
      exact Point.some_ne_zero _ hd
  have div : addOrderOf generator ∣ Fintype.card curve.Point := addOrderOf_dvd_card
  rw [generator_order] at div
  obtain ⟨k,hk⟩ := div
  rw [hk] at upper odd ⊢
  have lt : k < 3 := by
    by_contra! bad
    have le := (Nat.mul_le_mul_left n bad).trans upper
    exact (show ¬ n*3 ≤ modulus*2+1 by decide) le
  match k with
  | 0 => exact False.elim (odd (by simp))
  | 1 => exact Nat.mul_one n
  | 2 => exact False.elim (odd (dvd_mul_left _ _))
  | k+3 => omega

theorem all_killed (q : curve.Point) : killed q := by
  rw [killed, ← cofactor_one]
  exact card_nsmul_eq_zero' (x := q)

end P521.Spec

namespace P521.Spec
open P521.Projective

theorem addition {a b : XYZ K} {p q : curve.Point}
    (ha : represents a p) (hb : represents b q) :
    represents (plus curve.a₆ a b) (p+q) :=
  complete_add (all_killed p) (all_killed q) ha hb

def multiply (a r : XYZ K) : List Bool → XYZ K
  | [] => r
  | bit::bs =>
    let d := plus curve.a₆ r r
    multiply a (if bit then plus curve.a₆ d a else d) bs

theorem multiplication {a r : XYZ K} {p q : curve.Point}
    (ha : represents a p) (hr : represents r q) (bs : List Bool) :
    represents (multiply a r bs) (ladder p q bs) := by
  induction bs generalizing r q with
  | nil => exact hr
  | cons b bs ih =>
    have hd := addition hr hr
    cases b
    · exact ih hd
    · exact ih (addition hd ha)

theorem scalar_product {a : XYZ K} {p : curve.Point} (ha : represents a p) (bs : List Bool) :
    represents (multiply a ⟨0,1,0⟩ bs) (digits 0 bs • p) := by
  rw [← ladder_eq, zero_smul ℕ p]
  apply multiplication ha
  exact ⟨1,one_ne_zero,by simp [scale,xyz]⟩

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.cofactor_one, ``P521.Spec.addition, ``P521.Spec.scalar_product] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
