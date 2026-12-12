import MuSigNonceROM
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic

/-!
Lazy random-oracle game for a valid MuSig2 NonceGen call. The game
samples the two actual framed addresses, then runs the existing
executable `start` with those entries available. Returning the cache
keeps subsequent queries (and nonce replay) observable to a continuation.

This is a local game hop, not an unforgeability proof. Freshness means
*both addresses were absent at entry*, not merely that the caller
supplied a new random string. No assumption of uniform scalars after
reduction, nor of deterministically distinct output nonces, is needed.
-/

namespace P521.Spec.Security.MuSig

open OracleComp OracleSpec

abbrev nonceSpec := Bytes →ₒ Draw
abbrev Cache := nonceSpec.QueryCache

-- The only queries made by start have width 98. Keep the supplied
-- profile as the interpretation of any unsupported or uncached call.
def cached (sp : Profile) (c : Cache) : Profile :=
  ⟨sp.id, fun q w =>
    match w, c q with
    | 98, some x => be 98 x.val
    | _, _ => sp.expand q w⟩

def run (sp : Profile) (s : Session) (c : Cache) : ProbComp (Option Secrets × Cache) := do
  let (_, c₁) ← (nonceSpec.randomOracle (s.request sp.id .first)).run c
  let (_, c₂) ← (nonceSpec.randomOracle (s.request sp.id .second)).run c₁
  return (start (cached sp c₂) s.group s.index s.secret s.message s.fresh, c₂)

def store (id : String) (s : Session) (c : Cache) (x y : Draw) : Cache :=
  (c.cacheQuery (s.request id .first) x).cacheQuery (s.request id .second) y

variable {s t : Session} {sp : Profile} {c : Cache} {x y : Draw}

private theorem start_cached (hs : s.valid)
    (ha : c (s.request sp.id .first) = some x)
    (hb : c (s.request sp.id .second) = some y) :
    start (cached sp c) s.group s.index s.secret s.message s.fresh = sampled s x y := by
  apply start_eq_sampled _ hs
  · simp [cached, ha]
  · simp [cached, hb]

theorem run_fresh (hs : s.valid)
    (ha : c (s.request sp.id .first) = none)
    (hb : c (s.request sp.id .second) = none) :
    run sp s c = (do
      let x ← $ᵗ Draw
      let y ← $ᵗ Draw
      return (sampled s x y, store sp.id s c x y)) := by
  unfold run
  rw [randomOracle.run_eq, ha]
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro x
  rw [randomOracle.run_eq, QueryCache.cacheQuery_of_ne _ _ (slots_ne s sp.id).symm, hb]
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  intro y
  rw [start_cached (x := x) (y := y) hs]
  · rfl
  · rw [QueryCache.cacheQuery_of_ne _ _ (slots_ne s sp.id), QueryCache.cacheQuery_self]
  · exact QueryCache.cacheQuery_self _ _ _

-- Re-running on the same transcript is deterministic, even on rejection.
theorem run_replay (sp : Profile) (hs : s.valid) (c : Cache) (x y : Draw) :
    run sp s (store sp.id s c x y) =
      pure (sampled s x y, store sp.id s c x y) := by
  have ha : store sp.id s c x y (s.request sp.id .first) = some x := by
    unfold store
    rw [QueryCache.cacheQuery_of_ne _ _ (slots_ne s sp.id), QueryCache.cacheQuery_self]
  have hb : store sp.id s c x y (s.request sp.id .second) = some y :=
    QueryCache.cacheQuery_self _ _ _
  unfold run
  rw [randomOracle.run_eq, ha]
  simp only [pure_bind]
  rw [randomOracle.run_eq, hb]
  simp only [pure_bind, start_cached hs ha hb]

-- In particular, writing this pair cannot affect a different signer's
-- session with distinct fresh bytes, even in the same message mode.
theorem store_other (id : String) (c : Cache) (x y : Draw) (j : Slot)
    (hs : ∀ b ∈ s.fields, b.size < 2^64) (ht : ∀ b ∈ t.fields, b.size < 2^64)
    (hne : t.fresh ≠ s.fresh) :
    store id s c x y (t.request id j) = c (t.request id j) := by
  have ne (k : Slot) : t.request id j ≠ s.request id k :=
    fun h => hne (same_request ht hs h).2.1
  unfold store
  rw [QueryCache.cacheQuery_of_ne _ _ (ne .second), QueryCache.cacheQuery_of_ne _ _ (ne .first)]

end P521.Spec.Security.MuSig
