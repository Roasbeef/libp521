import MuSigInteractive

namespace P521.Spec.Security.MuSig

open OracleSpec

set_option exponentiation.threshold 2048

/-- The nonce cache stores only 66-byte draws. The 32-byte challenge bypasses it. -/
def Clean (sp : Profile) (c : Cache) : Prop :=
  ∀ xs, c (query sp.id 66 "musig/binding" xs) = none

theorem clean_empty (sp : Profile) : Clean sp ∅ := by
  intro xs
  rfl

theorem Clean.store_nonce {sp : Profile} {c : Cache} (h : Clean sp c)
    (mode : Option Bytes) (slot : Slot) (fields : List Bytes) (x : Draw) :
    Clean sp (c.cacheQuery (query sp.id 66 (label mode slot) fields) x) := by
  intro xs
  rw [QueryCache.cacheQuery_of_ne]
  · exact h xs
  intro eq
  have right : (text (label mode slot)).size < 2^64 := by
    cases mode <;> cases slot <;> simp only [label] <;> decide
  have same := (domain_inj (by decide) right (by decide) (by decide) eq).1
  cases mode <;> cases slot <;> simp [label] at same

theorem prepare_cached (sp : Profile) (c : Cache) (g : Roster) (m : Bytes)
    (pairs : List Bytes) (clean : Clean sp c) :
    prepare (cached sp c) g m pairs = prepare sp g m pairs := by
  have fixed (xs : List Bytes) :
      hash (cached sp c) "musig/binding" xs = hash sp "musig/binding" xs := by
    simp [hash, derive_eq, cached, clean xs]
  have short (xs : List Bytes) : shortChallenge (cached sp c) xs = shortChallenge sp xs := by
    simp [shortChallenge, derive_eq, cached]
  simp only [prepare, fixed, short]

theorem attempt_cached (sp : Profile) (c : Cache) (t : Option Secrets)
    (d : Nat) (m : Bytes) (pairs : List Bytes) (clean : Clean sp c) :
    attempt (cached sp c) t d m pairs = attempt sp t d m pairs := by
  simp only [attempt, share, prepare_cached sp c _ m pairs clean]

end P521.Spec.Security.MuSig
