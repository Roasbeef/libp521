import Group

namespace P521.Spec

-- These identities concern scalars below n and the points they name. They
-- say nothing about hashing, encodings or the security of the scheme.

-- Write the parity sign of a nonce point as a choice between Q and -Q.
def flip (y : Nat) (q : curve.Point) := if y % 2 = 0 then q else -q

private theorem cast_inj {a b : Nat} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

private theorem signed_cast (t y : Nat) (h : t ≤ n) :
    (signed t y : ZMod n) = if y % 2 = 0 then (t : ZMod n) else -t := by
  unfold signed
  split
  · rfl
  · rw [ZMod.natCast_mod, Nat.cast_sub h, ZMod.natCast_self, zero_sub]

theorem signed_lt (t y : Nat) (h : t < n) : signed t y < n := by
  unfold signed
  split
  · exact h
  · exact Nat.mod_lt _ (by decide)

theorem signed_signed (t y : Nat) (h : t < n) : signed (signed t y) y = t := by
  apply cast_inj (signed_lt _ _ (signed_lt _ _ h)) h
  rw [signed_cast _ _ (signed_lt _ _ h).le, signed_cast _ _ h.le]
  split <;> simp

-- Completing adds the signed secret. Its sign follows the parity of R.
theorem adapt_scalar (k e d t y : Nat) (hk : k < n) (ht : t < n) :
    (response (signed k y) e d + signed t y) % n =
      response (signed ((k+t)%n) y) e d := by
  apply cast_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  simp only [response, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  rw [signed_cast _ _ hk.le, signed_cast _ _ ht.le,
    signed_cast _ _ (Nat.mod_lt _ (by decide)).le, ZMod.natCast_mod, Nat.cast_add]
  split <;> ring

-- Subtracting the pre-signature response recovers the secret itself.
theorem extract_scalar (z t y : Nat) (hz : z < n) (ht : t < n) :
    signed (((z + signed t y) % n + n - z) % n) y = t := by
  have diff : ((z + signed t y) % n + n - z) % n = signed t y := by
    apply cast_inj (Nat.mod_lt _ (by decide)) (signed_lt _ _ ht)
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod,
      ZMod.natCast_self, Nat.cast_add]
    ring
  rw [diff, signed_signed _ _ ht]

-- An honest pre-signature satisfies the pre-verification equation.
theorem presign_equation (k e d t y : Nat) (hk : k < n) :
    response (signed k y) e d • generator - e • (d • generator) =
      flip y ((k • generator + t • generator) - t • generator) := by
  rw [schnorr_response, normalize_key _ _ hk, add_sub_cancel_right]
  rfl

-- Any response satisfying the pre-verification equation completes to the
-- equation Verify checks, with the parity sign of the carried point R.
theorem adapt_equation (z e t y : Nat) (key nonce : curve.Point) (ht : t < n)
    (pre : z • generator - e • key = flip y (nonce - t • generator)) :
    ((z + signed t y) % n) • generator - e • key = flip y nonce := by
  rw [reduce_action generator generator_annihilated, add_smul, normalize_key _ _ ht,
    add_sub_right_comm, pre]
  unfold flip
  split <;> abel

-- The honest path end to end: the completed response is an ordinary one.
theorem completed_equation (k e d t y : Nat) (hk : k < n) (ht : t < n) :
    ((response (signed k y) e d + signed t y) % n) • generator - e • (d • generator) =
      flip y (k • generator + t • generator) :=
  adapt_equation _ _ _ _ _ _ ht (presign_equation k e d t y hk)

-- Any valid signature that shares the nonce coordinate of a valid
-- pre-signature reveals the secret, whoever completed it.
theorem extract_equation (z s e t y : Nat) (key nonce : curve.Point) (hz : z < n)
    (pre : z • generator - e • key = flip y (nonce - t • generator))
    (sig : s • generator - e • key = flip y nonce) :
    signed ((s + n - z) % n) y • generator = t • generator := by
  have diff : ((s + n - z) % n) • generator = s • generator - z • generator := by
    rw [reduce_action generator generator_annihilated, eq_sub_iff_add_eq, ← add_smul,
      show s + n - z + z = s + n by omega, add_smul, generator_annihilated, add_zero]
  rw [normalize_key _ _ (Nat.mod_lt _ (by decide)), diff]
  rw [sub_eq_iff_eq_add] at pre sig
  rw [pre, sig]
  unfold flip
  split <;> abel

end P521.Spec

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.signed_signed, ``P521.Spec.adapt_scalar,
      ``P521.Spec.extract_scalar, ``P521.Spec.presign_equation,
      ``P521.Spec.adapt_equation, ``P521.Spec.completed_equation,
      ``P521.Spec.extract_equation] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
