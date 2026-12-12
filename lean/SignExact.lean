import OracleLoop

namespace P521.Spec.Triple

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

-- Both witnesses refer to the same projective multiplication.
private theorem identify (x d : Nat) (pk : Bytes) (small : x < n)
    (nz : x ≠ 0) (pair : evenEncoding x d pk) :
    d = signed x (base x).y ∧ pk = be 66 (base x).x := by
  have oracle := oracle_even x small nz
  exact ⟨pair.1.trans oracle.1.symm,pair.2.trans oracle.2.symm⟩

-- The executable example has no failure flag. Give it the same
-- two input checks as Profile.Sign before comparing its output.
def signingSpec (sp : Profile) (x : Nat) (m aux : Bytes) : Option Bytes :=
  if x < n ∧ x ≠ 0 then
    let pk := be 66 (base x).x
    let d := signed x (base x).y
    if signNonce sp d pk m aux = 0 then none else some (schnorr sp x m aux)
  else none

theorem signTrace_exact (sp : Profile) (x : Nat) (m aux : Bytes) (out : Option Bytes)
    (trace : signTrace sp x m aux out) : out = signingSpec sp x m aux := by
  unfold signTrace at trace
  unfold signingSpec
  by_cases valid : x < n ∧ x ≠ 0
  case neg =>
    rw [ite_eq_right valid] at trace ⊢
    exact trace
  rw [ite_eq_left valid] at trace ⊢
  obtain ⟨d,pk,key,rest⟩ := trace
  obtain ⟨rfl,rfl⟩ := identify _ _ _ valid.1 valid.2 key
  let pk := be 66 (base x).x
  let d := signed x (base x).y
  let k := signNonce sp d pk m aux
  change (if k = 0 then out = none else _) at rest
  change out = if k = 0 then none else some (schnorr sp x m aux)
  by_cases zero : k = 0
  · rw [ite_eq_left zero] at rest ⊢
    exact rest
  rw [ite_eq_right zero] at rest ⊢
  obtain ⟨a,r,nonce,result⟩ := rest
  have bound : k < n := Nat.mod_lt _ prime_n.pos
  have pass := response_accepted sp pk m r x d k a valid.1 valid.2 bound zero key nonce
  rcases result with ⟨_,success⟩ | ⟨fail,_⟩
  · obtain ⟨rfl,rfl⟩ := identify k a r bound zero nonce
    exact success
  exact False.elim (fail pass)

-- The public wrapper uses the error branch exactly when no
-- signature bytes are returned.
theorem signTrace_failure (sp : Profile) (x : Nat) (m aux : Bytes) (out : Option Bytes)
    (trace : signTrace sp x m aux out) :
    out = none ↔ n ≤ x ∨ x = 0 ∨
      signNonce sp (signed x (base x).y) (be 66 (base x).x) m aux = 0 := by
  rw [signTrace_exact _ _ _ _ _ trace,signingSpec]
  dsimp only
  split
  · split <;> simp_all
  · simp; omega

theorem signTrace_success (sp : Profile) (x : Nat) (m aux sig : Bytes)
    (trace : signTrace sp x m aux (some sig)) :
    x < n ∧ x ≠ 0 ∧ sig = schnorr sp x m aux ∧
    ∃ r s : Bytes, r.size = 66 ∧ s.size = 66 ∧ sig = r ++ s ∧
      accepts sp (be 66 (base x).x) m r s := by
  have eq := signTrace_exact _ _ _ _ _ trace
  unfold signingSpec at eq
  dsimp only at eq
  split at eq
  · rename_i valid
    split at eq
    · contradiction
    rename_i nonzero
    have same := Option.some.inj eq
    refine ⟨valid.1,valid.2,same,?_⟩
    rw [same]
    exact oracle_signature sp x m aux valid.1 valid.2 nonzero
  contradiction

end P521.Spec.Triple

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.Triple.signTrace_exact, ``P521.Spec.Triple.signTrace_failure,
      ``P521.Spec.Triple.signTrace_success] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
