import Packed
import MuSigExtensions
import ScalarBytes
import DraftLift
import AdaptorGroup
import Batch
import Coordinates

namespace P521.Packed
open Spec WeierstrassCurve.Affine

set_option exponentiation.threshold 2048

-- Leave bits 521 through 526 in x. Any set bit there makes x ≥ p.
def unpack (bs : Bytes) : Option J :=
  if bs.size = 66 then liftX (be 66 (num bs % 2^527)) (num bs / 2^527)
  else none

private theorem num_x (a : Nat) (h : a < 2^527) : num (be 66 a) = a :=
  Triple.num_be _ _ (lt_trans h (by decide))

-- The sign bit selects the original y, even for an odd point.
theorem roundtrip (x y : K) (h : curve.Nonsingular x y) :
    unpack (pack ⟨x.val,y.val,1⟩) = some ⟨x.val,y.val,1⟩ := by
  have hx : x.val < p := modulus_eq ▸ x.val_lt
  have small : x.val < 2^527 := lt_trans hx (by decide)
  have bound : word x.val y.val < 256^66 := by unfold word; omega
  have lo : word x.val y.val % 2^527 = x.val := by unfold word; omega
  have hi : word x.val y.val / 2^527 = y.val%2 := by unfold word; omega
  change unpack (be 66 (word x.val y.val)) = _
  rw [unpack, ite_eq_left (by simp [be]), Triple.num_be _ _ bound, lo, hi]
  exact liftX_recovers _ x y h (by simp [be]) (num_x _ small)

-- Any successful parse identifies a finite curve point and reproduces
-- every input byte, ruling out alternate encodings from reserved bits.
theorem canonical (bs : Bytes) (q : J) (h : unpack bs = some q) :
    pack q = bs ∧ ∃ x y : K, curve.Nonsingular x y ∧ q = ⟨x.val,y.val,1⟩ := by
  unfold unpack at h
  split at h
  · rename_i size
    obtain ⟨_,x,y,onCurve,hx,hy,hq⟩ := liftX_sound _ _ _ h
    refine ⟨?_, x, y, onCurve, hq⟩
    rw [num_x _ (Nat.mod_lt _ (by decide))] at hx
    rw [hq]
    change be 66 (x.val + (y.val%2) * 2^527) = bs
    rw [← hx, hy, Nat.mul_comm, Nat.mod_add_div, ← size, Triple.be_num]
  · contradiction

-- The private and public paths agree for a common tweak.
theorem normal_child (s : Profile) (d i : Nat) (chain : Bytes) (hi : i < 2^31) :
    let t := (Packed.split s "hd/normal" [chain, pointBytesOf d, be 4 i]).1
    (Packed.child s (d, chain) i).1 • generator = d • generator + t • generator := by
  simp only [Packed.child, ite_eq_right (Nat.not_le.mpr hi)]
  exact public_derivation _ _

-- Use the actual nonce scalar and secret for either parity.
theorem verify_response (k e d : Nat) :
    response k e d • generator = k • generator + e • (d • generator) :=
  sub_eq_iff_eq_add.mp (schnorr_response k e d)

-- The same share equation works with either nonce generation mode.
theorem share (u v b e a d : Nat) :
    response ((u+b*v)%n) e (a*d%n) • generator =
      (u • generator + b • (v • generator)) + e • (a • (d • generator)) := by
  rw [verify_response, public_derivation, reduce_action generator generator_annihilated,
    mul_smul, mul_smul]

-- The aggregate key gains tG. Adding e*t once after summation
-- preserves the Schnorr equation for any list of checked shares.
theorem aggregate_tweaked (xs : List Share) (e t : Nat)
    (valid : ∀ s ∈ xs, s.response • generator = s.nonce + e • s.key) :
    response ((xs.map Share.response).sum % n) e t • generator =
      (xs.map Share.nonce).sum + e • ((xs.map Share.key).sum + t • generator) := by
  rw [verify_response,sub_eq_iff_eq_add.mp (aggregate_verified xs e valid),
    nsmul_add,add_assoc]

theorem complete (z e t : Nat) (key r : curve.Point)
    (pre : z • generator - e • key = r - t • generator) :
    ((z+t)%n) • generator - e • key = r := by
  rw [public_derivation, add_sub_right_comm, pre, sub_add_cancel]

theorem extract (z t : Nat) (hz : z < n) (ht : t < n) :
    ((z+t)%n + n - z)%n = t := by
  exact extract_scalar z t hz ht

end P521.Packed

open Lean Elab Command in
run_cmd do
  for name in [``P521.Packed.roundtrip, ``P521.Packed.canonical,
      ``P521.Packed.normal_child, ``P521.Packed.verify_response,
      ``P521.Packed.aggregate_tweaked, ``P521.Spec.claim_once,
      ``P521.Packed.share, ``P521.Packed.complete, ``P521.Packed.extract,
      ``P521.Spec.Batch.complete, ``P521.Spec.aggregate_verified] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([ ``propext, ``Classical.choice, ``Quot.sound ].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
