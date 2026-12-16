import MuSigInteractive

namespace P521.Spec.Security.MuSig

open OracleSpec

/-- The two hashes used by Finish still use the supplied profile. -/
def Clean (sp : Profile) (c : Cache) : Prop :=
  ∀ l ∈ ["musig/binding", "schnorr/challenge"], ∀ xs, c (query sp.id 66 l xs) = none

theorem clean_empty (sp : Profile) : Clean sp ∅ := by
  intro l _ xs
  rfl

theorem Clean.store_nonce {sp : Profile} {c : Cache} (h : Clean sp c)
    (mode : Option Bytes) (slot : Slot) (fields : List Bytes) (x : Draw) :
    Clean sp (c.cacheQuery (query sp.id 66 (label mode slot) fields) x) := by
  intro l hl xs
  rw [QueryCache.cacheQuery_of_ne]
  · exact h l hl xs
  intro eq
  have left : (text l).size < 2^64 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> decide
  have right : (text (label mode slot)).size < 2^64 := by
    cases mode <;> cases slot <;> simp only [label] <;> decide
  have same := (domain_inj left right (by decide : 66 < 2^64) (by decide : 66 < 2^64) eq).1
  subst l
  cases mode <;> cases slot <;> simp [label] at hl

theorem prepare_cached (sp : Profile) (c : Cache) (g : Roster) (m : Bytes)
    (pairs : List Bytes) (clean : Clean sp c) :
    prepare (cached sp c) g m pairs = prepare sp g m pairs := by
  have fixed (l : String) (hl : l ∈ ["musig/binding", "schnorr/challenge"]) (xs : List Bytes) :
      hash (cached sp c) l xs = hash sp l xs := by
    simp [hash, derive_eq, cached, clean l hl xs]
  simp only [prepare, fixed "musig/binding" (by simp), fixed "schnorr/challenge" (by simp)]

theorem attempt_cached (sp : Profile) (c : Cache) (t : Option Secrets)
    (d : Nat) (m : Bytes) (pairs : List Bytes) (clean : Clean sp c) :
    attempt (cached sp c) t d m pairs = attempt sp t d m pairs := by
  simp only [attempt, share, prepare_cached sp c _ m pairs clean]

end P521.Spec.Security.MuSig
