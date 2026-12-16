import Group

namespace P521.Spec

-- These identities concern scalars below n and the points they name. They
-- say nothing about hashing, encodings or the security of the scheme.

private theorem cast_inj {a b : Nat} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

-- Completion adds the same secret for both parities of the packed nonce.
theorem adapt_scalar (k e d t : Nat) :
    (response k e d + t) % n = response ((k+t)%n) e d := by
  unfold response
  rw [Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_right_comm]

theorem extract_scalar (z t : Nat) (hz : z < n) (ht : t < n) :
    ((z+t)%n + n - z)%n = t := by
  apply cast_inj (Nat.mod_lt _ (by decide)) ht
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod,
    ZMod.natCast_self, Nat.cast_add]
  ring

-- An honest pre-signature satisfies the pre-verification equation.
theorem presign_equation (k e d t : Nat) :
    response k e d • generator - e • (d • generator) =
      (k • generator + t • generator) - t • generator := by
  rw [schnorr_response,add_sub_cancel_right]

-- Any pre-verification equation completes to the ordinary Schnorr equation.
theorem adapt_equation (z e t : Nat) (key nonce : curve.Point)
    (pre : z • generator - e • key = nonce - t • generator) :
    ((z+t)%n) • generator - e • key = nonce := by
  rw [public_derivation,add_sub_right_comm,pre,sub_add_cancel]

theorem completed_equation (k e d t : Nat) :
    ((response k e d + t)%n) • generator - e • (d • generator) =
      k • generator + t • generator :=
  adapt_equation _ _ _ _ _ (presign_equation k e d t)

-- The two checked equations share a packed nonce and a challenge.
theorem extract_equation (z s e t : Nat) (key nonce : curve.Point) (hz : z < n)
    (pre : z • generator - e • key = nonce - t • generator)
    (sig : s • generator - e • key = nonce) :
    ((s+n-z)%n) • generator = t • generator := by
  have diff : ((s+n-z)%n) • generator = s • generator - z • generator := by
    rw [reduce_action generator generator_annihilated, eq_sub_iff_add_eq, ← add_smul,
      show s + n - z + z = s + n by omega, add_smul, generator_annihilated, add_zero]
  rw [sub_eq_iff_eq_add] at pre sig
  rw [diff,pre,sig]
  abel

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.adapt_scalar,
      ``P521.Spec.extract_scalar, ``P521.Spec.presign_equation,
      ``P521.Spec.adapt_equation, ``P521.Spec.completed_equation,
      ``P521.Spec.extract_equation] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
