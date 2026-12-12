import PointBridge

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

-- The signer weight already includes the aggregate key sign. Only
-- the combined nonce changes sign with the aggregate nonce parity.
def shareCheck (key first second : Triple) (z b e w odd : Nat) : Prop :=
  let r := first.sum (second.scanDigits b 130)
  let signedR := if odd = 0 then r else (⟨r.x,(p-r.y)%p,r.z⟩ : Triple)
  let lhs := accumulate z 105
  let rhs := signedR.sum (key.scanDigits (e*w%n) 130)
  mul lhs.x rhs.z = mul rhs.x lhs.z ∧ mul lhs.y rhs.z = mul rhs.y lhs.z

theorem share_check_correct (key first second : Triple) (z b e w odd : Nat)
    {q u v : curve.Point} (hk : represents key.coords q)
    (ha : represents first.coords u) (hc : represents second.coords v)
    (hz : z < n) (hb : b < n) :
    shareCheck key first second z b e w odd ↔
      z • generator = (if odd = 0 then u + b • v else -(u + b • v)) + (e*w) • q := by
  let r := first.sum (second.scanDigits b 130)
  have rep : represents r.coords (u + b • v) :=
    sum_correct _ _ ha (mul_correct _ hc _ (lt_trans hb (by decide)))
  have rhs : represents (if odd = 0 then r else (⟨r.x,(p-r.y)%p,r.z⟩ : Triple)).coords
      (if odd = 0 then u + b • v else -(u + b • v)) := by
    split
    · exact rep
    have small : r.y < p := Nat.mod_lt _ (by decide)
    have neg : (((p-r.y)%p : Nat) : K) = -(r.y : K) := by
      rw [← modulus_eq,ZMod.natCast_mod,Nat.cast_sub (modulus_eq ▸ small.le),
        ZMod.natCast_self,zero_sub]
    simp only [coords,neg]
    exact negate_coordinates rep
  have prod := mul_correct _ hk (e*w%n) (lt_trans (Nat.mod_lt _ prime_n.pos) (by decide))
  rw [reduce_action q (all_killed q)] at prod
  exact equal_correct _ _ (mulBase_correct z (lt_trans hz (by decide))) (sum_correct _ _ rhs prod)

-- Match the scalar returned by wp_partial, including a zero response.
theorem share_accepted (key first second : Triple) (d a c b e w odd : Nat)
    (hk : represents key.coords (d • generator))
    (ha : represents first.coords (a • generator))
    (hc : represents second.coords (c • generator))
    (hb : b < n) (bit : odd ≤ 1) :
    shareCheck key first second (response (signed ((a+b*c)%n) odd) e (w*d)) b e w odd := by
  apply (share_check_correct _ _ _ (response (signed ((a+b*c)%n) odd) e (w*d)) b e w odd hk ha hc (Nat.mod_lt _ prime_n.pos) hb).mpr
  rw [response,reduce_action generator generator_annihilated,add_smul,
    normalize_key _ _ (Nat.mod_lt _ prime_n.pos),reduce_action generator generator_annihilated,
    add_smul,← mul_smul,← mul_smul,← Nat.mul_assoc, Nat.mod_eq_of_lt (show odd < 2 by omega)]

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.share_check_correct, ``P521.Spec.Triple.share_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
