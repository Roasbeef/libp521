import P521Schnorr

/-!
A typed Schnorr game with a short challenge. The signing nonce, secret
and response still range over F. This file uses libp521's packed codec
and VCVio's Fiat-Shamir theorem. It does not model the byte-level nonce
derivation, the actual XOF or the MuSig2 signing oracle.
-/
open OracleComp OracleSpec DiffieHellman
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

namespace P521.Short

variable {F : Type} [Field F] [SampleableType F]
  {G C : Type} [AddCommGroup G] [Module F G] [DecidableEq G] [SampleableType G]
  {E : Type} [SampleableType E]
  (g : G) (codec : PackedSchnorr.Codec G C) (embed : E → F)

def sigma : SigmaProtocol ProbComp G F C F E F (fun pk sk => decide (sk • g = pk)) where
  commit _ _ := do
    let k ← $ᵗ F
    return (codec.encode (k • g), k)
  respond _ sk k e := pure (k + embed e * sk)
  verify pk x e s := decide (s • g = codec.lift x + embed e • pk)
  sim _ := codec.encode <$> ($ᵗ G)
  extract a z b w := (Schnorr.sigma F G g).extract (embed a) z (embed b) w

omit [SampleableType E] in
theorem complete : (sigma g codec embed).PerfectlyComplete := by
  intro pk sk h ω
  rw [← prEvent_eq_evalDist_singleton]
  have key : sk • g = pk := of_decide_eq_true h
  have check (k : F) (e : E) :
      (k + embed e * sk) • g = codec.lift (codec.encode (k • g)) + embed e • pk := by
    rw [add_smul,mul_smul,key,codec.correct]
  simp only [sigma,monad_norm]
  simp [check]

omit [SampleableType E] in
theorem sound (inj : Function.Injective embed) : (sigma g codec embed).SpeciallySound := by
  intro pk x c d z w h hv hw
  exact Schnorr.sigma_speciallySound F G g pk (codec.lift x) (embed c) (embed d) z w
    (inj.ne h) hv hw

def simulator (pk : G) : ProbComp (C × E × F) := do
  let e ← $ᵗ E
  let s ← $ᵗ F
  return (codec.encode (s • g - embed e • pk),e,s)

theorem hvzk : (sigma g codec embed).PerfectHVZK (simulator g codec embed) := by
  intro pk sk h
  have key : sk • g = pk := of_decide_eq_true h
  simp only [ChallengeVerifyProtocol.realTranscript_probComp,sigma,simulator,monad_norm]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro e
  have shift : Function.Bijective (fun k : F => k + embed e * sk) :=
    (Equiv.addRight (embed e * sk)).bijective
  have eq := SampleableType.map_uniformSample_evalDistEq_of_bijective shift
  refine EvalDistEq.trans ?_ (eq.bind_left (fun s =>
    pure (codec.encode (s • g - embed e • pk),e,s)))
  simp only [bind_map_left,add_smul,mul_smul,key,add_sub_cancel_right]
  exact EvalDistEq.rfl

theorem predictability [Fintype F] (hg : Function.Bijective (· • g : F → G)) :
    (sigma g codec embed).simCommitPredictability (simulator g codec embed)
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  let : Fintype G := Fintype.ofBijective _ hg
  intro pk x
  unfold simulator
  apply prEvent_bind_le_of_forall_le
  intro e
  rw [← map_eq_pure_bind,prEvent_map]
  have h := SampleableType.prEvent_uniformSample_comp_of_bijective
    (f := fun s : F => s • g - embed e • pk)
    ((Equiv.subRight (embed e • pk)).bijective.comp hg) (· = codec.lift x)
  rw [SampleableType.prEvent_uniformSample_eq_singleton,← Fintype.card_of_bijective hg] at h
  refine le_trans ?_ h.le
  apply prEvent_mono
  intro s eq
  exact (codec.correct _).symm.trans (congrArg codec.lift eq)

variable [Fintype F] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Inhabited E] (M : Type) [DecidableEq M]

theorem euf_cma (hg : Function.Bijective (· • g : F → G))
    (inj : Function.Injective embed)
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM (sigma g codec embed) (dlogGenerable F g) M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := C) (Chal := E)
      (S' := C × F) (oa := adv.main pk) qS qH) :
    let eps := SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := C) (Chal := E) M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (Fintype.card F : ℝ≥0∞)⁻¹)
    eps * (eps / (qH + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv E) ≤
      Pr{let x ← (hardRelationExperiment (dlogGenerable F g)
        (FiatShamir.cmaReduction (sigma g codec embed) (dlogGenerable F g) M
          (simulator g codec embed) adv qH))}[x = true] := by
  let : Inhabited F := ⟨0⟩
  have h := FiatShamir.euf_cma_bound (sigma g codec embed) (dlogGenerable F g) M
    (sound g codec embed inj) (simulator g codec embed) 0
    ((ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp (hvzk g codec embed))
    _ (predictability g codec embed hg) adv qS qH hQ
  simpa only [mul_zero,zero_add] using h

end P521.Short

namespace P521.Spec.SchnorrCurve.Short256

local instance : Fintype Point := Fintype.ofFinite _
local instance : DecidableEq Point := Classical.decEq _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : SampleableType Point := SampleableType.ofFintype _

abbrev E := Fin (2^256)

def embed (x : E) : Scalar := x.val

theorem inj : Function.Injective embed := by
  have hn : 2^256 < n := by decide
  intro x y h
  have ht := congrArg ZMod.val h
  simp only [embed, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans x.isLt hn),
    Nat.mod_eq_of_lt (lt_trans y.isLt hn)] at ht
  exact Fin.ext ht

abbrev proto := P521.Short.sigma generator codec embed

theorem challenge_cost : FiatShamir.challengeSpaceInv E = ((2:ℝ≥0∞)^256)⁻¹ := by
  simp only [FiatShamir.challengeSpaceInv, E, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

theorem p521_short_cma (adv : SignatureAlg.UnforgeableAdversary (FiatShamir.inROM
      proto keyGen Bytes)) (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := Bytes) (Commit := Option PackedPoint)
      (Chal := E) (S' := Option PackedPoint × Scalar) (oa := adv.main pk) qS qH) :
    let eps := SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := Option PackedPoint) (Chal := E) Bytes) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * (n : ℝ≥0∞)⁻¹)
    eps * (eps / (qH + 1 : ℝ≥0∞) - ((2 : ℝ≥0∞)^256)⁻¹) ≤
      Pr{let x ← (dlogExperiment generator (asDLog (FiatShamir.cmaReduction proto keyGen Bytes
        (P521.Short.simulator generator codec embed) adv qH)))}[x = true] := by
  rw [← packed_dlog]
  simpa only [ZMod.card, challenge_cost] using P521.Short.euf_cma generator codec embed
    Bytes generator_bijective inj adv qS qH hQ

#print axioms p521_short_cma

end P521.Spec.SchnorrCurve.Short256
end
