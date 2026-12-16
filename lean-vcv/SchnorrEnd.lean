import SchnorrWireBudget
import SchnorrMemoVerify

/-!
Combine the wire experiment with the typed P-521 reduction. The public
query budgets apply to every packed public key. The signing key itself
is uniform over the nonzero scalars.
-/
namespace P521.Spec.SchnorrAdapter
open OracleComp OracleSpec SchnorrRoute SchnorrCurve Security TwoRoleOracle DiffieHellman
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

local instance : Fintype Point := Fintype.ofFinite _
local instance : DecidableEq Point := Classical.decEq _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : SampleableType Point := SampleableType.ofFintype _

abbrev WireKey := { d : Scalar // d ≠ 0 }

local instance : Nonempty WireKey := ⟨⟨1,one_ne_zero⟩⟩
local instance : SampleableType WireKey := SampleableType.ofFintype _

private theorem average {A B : Type} [SampleableType A] [SampleableType B]
    [Fintype A] [Fintype B] (embed : A ↪ B) (f : A → ProbComp Bool) (g : B → ProbComp Bool)
    (loss : ℝ≥0∞) (h : ∀ d, Pr{let b ← f d}[b] ≤ Pr{let b ← g (embed d)}[b] + loss) :
    (Fintype.card A : ℝ≥0∞) * Pr{let b ← ($ᵗ A) >>= f}[b] ≤
      (Fintype.card B : ℝ≥0∞) * Pr{let b ← ($ᵗ B) >>= g}[b] + Fintype.card A * loss := by
  rw [SampleableType.natCast_card_mul_prEvent_uniformSample_bind,
      SampleableType.natCast_card_mul_prEvent_uniformSample_bind]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun d _ => h d)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine add_le_add ?_ le_rfl
  rw [← Finset.sum_map Finset.univ embed (fun b => Pr{let y ← g b}[y])]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)

def typedWin (id : String) (tail : Nat) (a : WireAdversary tail) (d : Scalar) :=
  (simulateQ HashOracle.romImpl (typedTrial id d tail a)).run' ∅

open scoped Classical in
theorem typed_average (id : String) (tail : Nat) (a : WireAdversary tail) :
    SignatureAlg.unforgeableAdvantage
      (FiatShamir.runtime (Commit := Option PackedPoint) (Chal := Scalar) Bytes)
      (augmentedAdversary id tail a) =
    Pr{let b ← ($ᵗ Scalar) >>= typedWin id tail a}[b = true] := by
  rw [SignatureAlg.unforgeableAdvantage,FiatShamir.runtime_eq_runtimeWithCache_empty,
    FiatShamir.runtimeWithCache_evalDist]
  rw [← prEvent_eq_evalDist_singleton]
  have key : P521Signature.keygen = liftM keyGen.gen := rfl
  rw [SignatureAlg.unforgeableExperiment,key,simulateQ_bind,OracleSpec.romImpl,roSim.run'_liftM_bind]
  unfold typedWin
  simp only [keyGen,dlogGenerable,bind_assoc,pure_bind,typedTrial,OracleSpec.romImpl]
  have beq : (fun a b : Bytes => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq Bytes) := Subsingleton.elim _ _
  have oeq : (fun a b : Option PackedPoint => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Option PackedPoint)) := Subsingleton.elim _ _
  rw [beq,oeq]

-- A wire key always encodes. The typed key generator also samples
-- zero, so its average has one extra nonnegative summand.
def wireWin (id : String) (tail : Nat) (a : WireAdversary tail) (d : WireKey) :
    ProbComp Bool :=
  match SchnorrCurve.encode (d.val • generator) with
  | none => pure false
  | some pk => Prod.fst <$> (simulateQ rawBare (byteGame id pk tail d.val a)).run' ∅

def wireAdvantage (id : String) (tail : Nat) (a : WireAdversary tail) : ℝ≥0∞ :=
  Pr{let b ← ($ᵗ WireKey) >>= wireWin id tail a}[b = true]

def wideLoss (qS qH : Nat) := (↑(qH + 2*qS + 1) : ℝ≥0∞) * drawEpsilon

theorem wire_to_typed (id : String) (tail : Nat) (a : WireAdversary tail) (qS qH : Nat)
    (hS : ∀ pk, (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : ∀ pk, (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    (Fintype.card WireKey : ℝ≥0∞) * wireAdvantage id tail a ≤
      (Fintype.card Scalar : ℝ≥0∞) * SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := Option PackedPoint) (Chal := Scalar) Bytes)
        (augmentedAdversary id tail a) + Fintype.card WireKey * wideLoss qS qH := by
  rw [typed_average]
  apply average (Function.Embedding.subtype (fun d : Scalar => d ≠ 0))
  intro d
  unfold wireWin
  cases key : SchnorrCurve.encode (d.val • generator) with
  | none =>
    have zero : d.val • generator = 0 := by
      cases eq : d.val • generator with
      | zero => rfl
      | some x y g => rw [eq] at key; contradiction
    exact False.elim (d.property (generator_bijective.1 (zero.trans (zero_smul Scalar generator).symm)))
  | some pk =>
    simp only [StateT.run'_eq,prEvent_map]
    exact (byteGame_le_memo id pk tail d.val d.property key a qS qH (hS pk) (hH pk)).trans
      (add_le_add (memo_le_typed id pk tail d.val key a) le_rfl)

private theorem nonzero_card {A : Type} [Fintype A] [DecidableEq A] (zero : A) :
    Fintype.card {a : A // a ≠ zero} = Fintype.card A - 1 := by
  rw [Fintype.card_subtype_compl (fun a => a = zero)]
  simp

-- Remove the distribution loss before accounting for the mass of
-- the nonzero keys in the typed key generator.
def adjusted (adv loss : ℝ≥0∞) : ℝ≥0∞ :=
  let k := ((n-1 : Nat) : ℝ≥0∞)
  (k * adv - k * loss) / n

theorem wire_euf_cma (id : String) (tail : Nat) (a : WireAdversary tail) (qS qH : Nat)
    (hS : ∀ pk, (a pk).IsQueryBoundP (fun t => charge true t = true) qS)
    (hH : ∀ pk, (a pk).IsQueryBoundP (fun t => charge false t = true) qH) :
    let h := qH + qS + 1
    let eps := adjusted (wireAdvantage id tail a) (wideLoss qS qH) -
      ((qS : ℝ≥0∞) * (qS + (h : ℝ≥0∞)) * (n : ℝ≥0∞)⁻¹)
    eps * (eps / (h + 1 : ℝ≥0∞) - FiatShamir.challengeSpaceInv Scalar) ≤
      Pr{let x ← dlogExperiment generator (asDLog (FiatShamir.cmaReduction
        rSigma keyGen Bytes (P521.PackedSchnorr.simulator Scalar generator codec)
        (augmentedAdversary id tail a) h))}[x = true] := by
  intro h eps
  have bound := wire_to_typed id tail a qS qH hS hH
  have size : Fintype.card WireKey = n-1 := by
    exact (nonzero_card (0 : Scalar)).trans (congrArg (· - 1) (ZMod.card n))
  rw [size,ZMod.card] at bound
  have lower : adjusted (wireAdvantage id tail a) (wideLoss qS qH) ≤
      SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := Option PackedPoint) (Chal := Scalar) Bytes)
        (augmentedAdversary id tail a) := by
    unfold adjusted
    rw [ENNReal.div_le_iff (by exact_mod_cast (by decide : n ≠ 0)) (by simp),mul_comm _ (n : ℝ≥0∞)]
    exact tsub_le_iff_right.mpr bound
  refine le_trans ?_ (p521_euf_cma (augmentedAdversary id tail a) qS h
    (augmented_budget id tail a qS qH hS hH))
  dsimp only [eps]
  gcongr

end
end P521.Spec.SchnorrAdapter
