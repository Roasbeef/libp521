import MuSigInteractive
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! One-round bad-event bound at a fixed adaptive history. The seed is
sampled *after* fixing the candidate session parameters and cache. -/

namespace P521.Spec.Security.MuSig

open OracleComp OracleSpec
open scoped ENNReal

/-- Both prequeries and repeated honest Start addresses count; the
log may include unanswered requests as well. The probability is over
an independent uniform seed, not sampling secrecy by the nonce oracle. -/
theorem prior_hit_bound (id : String) (s : Session) (seen : List Bytes)
    (fits : ∀ u b, b ∈ (withSeed s u).fields → b.size < 2^64) :
    Pr{let u ← $ᵗ Seed}[
      (withSeed s u).request id .first ∈ seen ∨
      (withSeed s u).request id .second ∈ seen] ≤
        (seen.length : ℝ≥0∞) / (256^32 : ℕ) := by
  rw [SampleableType.prEvent_uniformSample, Fintype.card_fin]
  gcongr
  let candidates := (List.finRange (256^32)).filter fun u =>
    decide ((withSeed s u).request id .first ∈ seen ∨
      (withSeed s u).request id .second ∈ seen)
  have same : Finset.univ.filter (fun u : Seed =>
      (withSeed s u).request id .first ∈ seen ∨
      (withSeed s u).request id .second ∈ seen) = candidates.toFinset := by
    ext u
    simp [candidates]
  rw [same]
  exact candidates.toFinset_card_le.trans (prior_hits id s seen fits)

theorem cache_hit_bound (sp : Profile) (s : Session) (c : Cache) (seen : List Bytes)
    (fits : ∀ u b, b ∈ (withSeed s u).fields → b.size < 2^64)
    (cover : ∀ q, (c q).isSome → q ∈ seen) :
    Pr{let u ← $ᵗ Seed}[
      (c ((withSeed s u).request sp.id .first)).isSome ∨
      (c ((withSeed s u).request sp.id .second)).isSome] ≤
        (seen.length : ℝ≥0∞) / (256^32 : ℕ) := by
  refine le_trans ?_ (prior_hit_bound sp.id s seen fits)
  apply prEvent_mono
  intro u hu
  exact hu.elim (Or.inl ∘ cover _) (Or.inr ∘ cover _)

end P521.Spec.Security.MuSig
