import ShareModel
import PointBridge

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000

theorem share_check_correct (key first second : Triple) (z b e w : Nat)
    {q u v : curve.Point} (hk : represents key.coords q)
    (ha : represents first.coords u) (hc : represents second.coords v)
    (hz : z < n) (hb : b < n) :
    shareCheck key first second z b e w ↔
      z • generator = (u + b • v) + (e*w) • q := by
  let r := first.sum (second.scanDigits b 130)
  have rep : represents r.coords (u + b • v) :=
    sum_correct _ _ ha (mul_correct _ hc _ (lt_trans hb (by decide)))
  have prod := mul_correct _ hk (e*w%n) (lt_trans (Nat.mod_lt _ prime_n.pos) (by decide))
  rw [reduce_action q (all_killed q)] at prod
  exact equal_correct _ _ (mulBase_correct z (lt_trans hz (by decide))) (sum_correct _ _ rep prod)

-- Match the scalar returned by wp_partial, including a zero response.
theorem share_accepted (key first second : Triple) (d a c b e w : Nat)
    (hk : represents key.coords (d • generator))
    (ha : represents first.coords (a • generator))
    (hc : represents second.coords (c • generator))
    (hb : b < n) :
    shareCheck key first second (response ((a+b*c)%n) e (w*d)) b e w := by
  apply (share_check_correct _ _ _ (response ((a+b*c)%n) e (w*d)) b e w hk ha hc (Nat.mod_lt _ prime_n.pos) hb).mpr
  rw [response,reduce_action generator generator_annihilated,add_smul,
    reduce_action generator generator_annihilated,
    add_smul,← mul_smul,← mul_smul,← Nat.mul_assoc]

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.share_check_correct, ``P521.Spec.Triple.share_accepted] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
