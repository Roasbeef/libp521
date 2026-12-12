import SchnorrNonceROM
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic

/-! Local nonce game: couple the exact checked signer to a fresh wide
    sample on a cache miss, and to the old answer on a repeated query.
    The returned table is part of the observation. -/

namespace P521.Spec.Security.Nonce

open OracleComp OracleSpec

abbrev oracle := Bytes →ₒ Draw
abbrev Cache := oracle.QueryCache

def run (sp : Profile) (s : Request) (c : Cache) : ProbComp (Option Bytes × Cache) := do
  let (_, c') ← (oracle.randomOracle (s.address sp)).run c
  return (signChecked (cached sp c') s.sk s.m s.aux, c')

variable {sp : Profile} {s : Request} {c : Cache} {x : Draw}

theorem preserve (hc : IsNonceTable sp c) (s : Request) (x : Draw) :
    IsNonceTable sp (c.cacheQuery (s.address sp) x) := by
  intro q h
  by_cases eq : q = s.address sp
  · exact ⟨s.fields sp, eq⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ eq] at h
    exact hc q h

theorem run_fresh (hs : s.valid) (hc : IsNonceTable sp c) (miss : c (s.address sp) = none) :
    run sp s c = (do
      let x ← $ᵗ Draw
      return (sampled sp s x, c.cacheQuery (s.address sp) x)) := by
  unfold run
  rw [randomOracle.run_eq, miss]
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro x
  rw [sign_cached hs (preserve hc s x) (QueryCache.cacheQuery_self _ _ _)]

theorem run_hit (hs : s.valid) (hc : IsNonceTable sp c) (hit : c (s.address sp) = some x) :
    run sp s c = pure (sampled sp s x, c) := by
  unfold run
  rw [randomOracle.run_eq, hit]
  simp only [pure_bind, sign_cached hs hc hit]

theorem run_replay (hs : s.valid) (hc : IsNonceTable sp c) (x : Draw) :
    let c' := c.cacheQuery (s.address sp) x
    run sp s c' = pure (sampled sp s x, c') :=
  run_hit hs (preserve hc s x) (QueryCache.cacheQuery_self _ _ _)

end P521.Spec.Security.Nonce
