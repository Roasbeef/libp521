import MuSigShare

namespace P521.Spec.Security.MuSig

open SchnorrCurve

structure Issued where
  group : Roster
  slot : Nat
  bound : Option Bytes
  pair : Bytes

def Issued.Checked (t : Issued) (sp : Profile) (pk m : Bytes) (pairs : List Bytes)
    (z : Bytes) : Prop :=
  t.group.keys[t.slot]? = some pk ∧
  (t.bound = none ∨ t.bound = some m) ∧
  pairs[t.slot]? = some t.pair ∧
  ∃ r, prepare sp t.group m pairs = some r ∧ checkShare t.group r t.slot z = some (num z)

private theorem mapped_at {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    {i : Nat} {x : α} {y : β} (ok : xs.mapM f = some ys)
    (input : xs[i]? = some x) (output : ys[i]? = some y) : f x = some y := by
  obtain ⟨hx, rfl⟩ := List.getElem?_eq_some_iff.mp input
  obtain ⟨hy, rfl⟩ := List.getElem?_eq_some_iff.mp output
  exact (List.mapM_eq_some_iff_forall₂.mp ok).get hx hy

private theorem unpack_point {raw : Bytes} {q : J} (ok : unpack raw = some q) :
    ∃ p : Point, q = affinePoint p := by
  simp only [unpack, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, _, _, lift⟩ := ok
  obtain ⟨_, x, y, h, _, _, eq⟩ := liftX_sound _ _ _ lift
  exact ⟨.some x y h, eq⟩

/-- A checked share uses the key and both nonce points from the issued slot. -/
theorem Issued.accepts {t : Issued} {sp : Profile} {pk m : Bytes} {pairs : List Bytes}
    {z : Bytes} (ok : t.Checked sp pk m pairs z) :
    ∃ r p u v, prepare sp t.group m pairs = some r ∧
      unpack pk = some (affinePoint p) ∧
      unpack (t.pair.extract 0 67) = some (affinePoint u) ∧
      unpack (t.pair.extract 67 134) = some (affinePoint v) ∧
      (ShareRow.mk t.group r t.slot z).accepts p u v := by
  obtain ⟨key, _, raw, r, prepared, checked⟩ := ok
  have check := checked
  simp only [checkShare, key, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at check
  obtain ⟨_, _, ⟨a, b⟩, pair, q, parsed, _⟩ := check
  obtain ⟨p, rfl⟩ := unpack_point parsed

  have prep := prepared
  simp only [prepare, Option.bind_eq_bind, Option.bind_eq_some_iff] at prep
  obtain ⟨_, _, ps, mapped, _, _, _, _, out⟩ := prep
  have same : ps = r.pairs := congrArg Round.pairs (Option.some.inj out)
  rw [same] at mapped
  have data := mapped_at mapped raw pair
  simp only [Option.bind_eq_some_iff] at data
  obtain ⟨_, _, _, first, _, second, out⟩ := data
  obtain ⟨u, rfl⟩ := unpack_point first
  obtain ⟨v, rfl⟩ := unpack_point second
  cases Option.some.inj out
  exact ⟨r, p, u, v, prepared, parsed, first, second, by simp [key, parsed], pair, checked⟩

end P521.Spec.Security.MuSig
