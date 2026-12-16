import ShareCheck
import Response

namespace P521.Spec.Triple
open P521.Projective

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

-- Successful decoding supplies a nonsingular affine point with
-- the requested parity. Its Z coordinate is exactly one.
theorem decoded_represents (bs : Bytes) (q : Triple)
    (h : decoded bs q) :
    ∃ y : K, ∃ ns : curve.Nonsingular (num bs % 2^527 : Nat) y,
      num bs % 2^527 < p ∧ y.val%2 = (num bs / 2^527) ∧
      represents q.coords (.some _ y ns) := by
  have lift := lift_correct (num bs % 2^527) (num bs / 2^527)
  unfold decoded at h
  dsimp only at lift h
  obtain ⟨good,rfl⟩ := h
  simp only [lift.1] at good
  obtain ⟨y,small,ns,bit⟩ := good
  refine ⟨y,ns,small,bit,1,one_ne_zero,?_⟩
  simp only [coords,lift.2 y ns bit,xyz,scale,one_mul,ZMod.natCast_zmod_val,Nat.cast_one]

theorem decoded_share (kb ab cb : Bytes) (key a c : Triple)
    (z b e w : Nat) (small : z < n) (bound : b < n)
    (hk : decoded kb key) (ha : decoded ab a) (hc : decoded cb c)
    (check : shareCheck key a c z b e w) :
    ∃ q u v : curve.Point, represents key.coords q ∧ represents a.coords u ∧
      represents c.coords v ∧
      z • generator = (u + b • v) + (e*w) • q := by
  obtain ⟨_,_,_,_,k⟩ := decoded_represents _ _ hk
  obtain ⟨_,_,_,_,first⟩ := decoded_represents _ _ ha
  obtain ⟨_,_,_,_,second⟩ := decoded_represents _ _ hc
  exact ⟨_,_,_,k,first,second,
    (share_check_correct key a c z b e w k first second small bound).mp check⟩

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.decoded_represents, ``P521.Spec.Triple.decoded_share] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
