import HardenedMulti
import SchnorrCurve
import DraftHD
import VCVio.CryptoFoundations.HardnessAssumptions.DiffieHellman

/-!
The HD simulator sees a compressed public key, including its parity.
Its successful output identifies the original scalar, not just a
representative of the same x coordinate.
-/
namespace P521.Spec.HDOracle.Multi

open SchnorrCurve OracleComp DiffieHellman
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

abbrev Parent := {d : Scalar // d ≠ 0}

local instance : Nonempty Parent := ⟨⟨1,one_ne_zero⟩⟩
local instance : SampleableType Parent := SampleableType.ofFintype _
local instance : SampleableType Scalar := SampleableType.ofFintype _

def parentSecret (d : Parent) : Secret :=
  ⟨d.val.val, Nat.pos_of_ne_zero fun h => d.property
    (ZMod.val_injective _ (by simpa using h)), d.val.val_lt⟩

def parents : ProbComp Secret := parentSecret <$> ($ᵗ Parent)

private theorem affine_injective : Function.Injective affinePoint := by
  intro p q h
  cases p <;> cases q <;> simp only [affinePoint,J.mk.injEq] at h
  · rfl
  · exact False.elim (zero_ne_one h.2.2)
  · exact False.elim (one_ne_zero h.2.2)
  · obtain ⟨hx,hy,_⟩ := h
    have ex := ZMod.val_injective _ hx
    have ey := ZMod.val_injective _ hy
    cases ex
    cases ey
    rfl

theorem exact_log (d : Parent) (k : Nat)
    (ok : IsLog (compressed (parentSecret d).val) k) : (k : Scalar) = d.val := by
  obtain ⟨pos,small,same⟩ := ok
  have eq := congrArg unpack same
  rw [unpack_compressed k small pos.ne', unpack_compressed _ (parentSecret d).property.2
    (parentSecret d).property.1.ne',Option.some.injEq,base_affine _ small,
    base_affine _ (parentSecret d).property.2] at eq
  apply generator_bijective.1
  change (k : Scalar) • generator = d.val • generator
  rw [nat_action,scalar_action]
  exact affine_injective eq

/-- The identity has a known discrete log and no compressed wire key. -/
def solver (cc : Bytes) (setup : PublicSetup) (k : Nat) : DLogAdversary Scalar Point :=
  fun _ p => if p = 0 then pure 0 else do
    let result ← simulate (pack (affinePoint p),cc) setup k
    return (result.2.getD 0 : Nat)

private def trial (cc : Bytes) (setup : PublicSetup) (k : Nat) (d : Scalar) :
    ProbComp Bool := do
  let x ← solver cc setup k generator (d • generator)
  return decide (x = d)

private theorem recover (cc : Bytes) (setup : PublicSetup) (k : Nat) (d : Parent) :
    Pr{let b ← simulate (compressed (parentSecret d).val, cc) setup k}[b.2.isSome] ≤
      Pr{let b ← trial cc setup k d.val}[b = true] := by
  have nz : d.val • generator ≠ 0 := fun h =>
    d.property (generator_bijective.1 (h.trans (zero_smul Scalar generator).symm))
  have pk : pack (affinePoint (d.val • generator)) = compressed (parentSecret d).val := by
    rw [compressed,base_affine _ (parentSecret d).property.2]
    rfl
  simp only [trial,solver,nz,↓reduceIte,pk,prEvent_norm,decide_eq_true_eq]
  apply prEvent_mono_of_support
  rintro ⟨bit,out⟩ mem has
  cases out with
  | none => contradiction
  | some x => exact exact_log d x (simulate_sound _ _ _ bit x mem)

-- Split the average into the omitted point and all the other inputs.
-- Keeping both terms also lets the master-key proof account for rejection.
theorem split_average {A : Type} [Fintype A] [DecidableEq A] [SampleableType A]
    (z : A) [SampleableType {a : A // a ≠ z}] (f : A → ProbComp Bool) :
    (Fintype.card A : ℝ≥0∞) * Pr{let b ← ($ᵗ A) >>= f}[b = true] +
      Pr{let b ← ($ᵗ {a : A // a ≠ z}) >>= fun d => f d.val}[b = true] =
    Fintype.card A * Pr{let b ← ($ᵗ {a : A // a ≠ z}) >>= fun d => f d.val}[b = true] +
      Pr{let b ← f z}[b = true] := by
  let win := fun d => Pr{let b ← f d}[b = true]
  have count : Fintype.card A = Fintype.card {a : A // a ≠ z} + 1 := by
    change _ = Fintype.card {d : A // ¬ d = z} + 1
    rw [Fintype.card_subtype_compl (fun d : A => d = z)]
    simp
    have : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨z⟩
    omega
  rw [SampleableType.natCast_card_mul_prEvent_uniformSample_bind (α := A)]
  rw [count,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      SampleableType.natCast_card_mul_prEvent_uniformSample_bind]
  have eq := Finset.sum_erase_add Finset.univ win (Finset.mem_univ z)
  rw [Finset.sum_subtype _ (p := fun d => d ≠ z) (by simp) win] at eq
  rw [← eq,add_assoc,add_comm (win z),← add_assoc]

-- The solver wins with certainty on zero. Giving the game this
-- additional input can only increase the average success probability.
private theorem add_zero_key {A : Type} [Fintype A] [DecidableEq A] [SampleableType A]
    (z : A) [SampleableType {a : A // a ≠ z}] (f : A → ProbComp Bool) (zero : f z = pure true) :
    Pr{let b ← ($ᵗ {a : A // a ≠ z}) >>= fun d => f d.val}[b = true] ≤
      Pr{let b ← ($ᵗ A) >>= f}[b = true] := by
  have h := split_average z f
  rw [zero,prEvent_pure,ite_eq_left rfl] at h
  have size : (Fintype.card A : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨z⟩).ne'
  apply (ENNReal.mul_le_mul_iff_right size (by simp)).mp
  apply (ENNReal.add_le_add_iff_right (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp
  rw [← h]
  exact add_le_add le_rfl (prEvent_le_one _)

/-- The setup takes the full parent xpub. The chain code and exposure
    budget are fixed before sampling the nonzero parent scalar. -/
theorem hardened_dlog (cc : Bytes) (setup : PublicSetup) (k : Nat) :
    let sim := parents >>= fun d => simulate (compressed d.val, cc) setup k
    ENNReal.absDiff Pr{let bit ← experiment parents cc setup k}[bit = true]
      Pr{let b ← sim}[b.1 = true] ≤
      (k : ℝ≥0∞) * prefixLoss +
        Pr{let ok ← dlogExperiment generator (solver cc setup k)}[ok = true] := by
  intro sim
  refine (hardened_130 parents cc setup k).trans (add_le_add le_rfl ?_)
  have zero : trial cc setup k 0 = pure true := by
    simp [trial,solver]
  refine le_trans ?_ (add_zero_key (0 : Scalar) (trial cc setup k) zero)
  have h := prEvent_bind_mono_of_forall_le ($ᵗ Parent)
    (fun d => simulate (compressed (parentSecret d).val,cc) setup k)
    (fun d => trial cc setup k d.val) (fun b => b.2.isSome = true)
    (fun b => b = true) (recover cc setup k)
  simpa only [parents,map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind] using h

end
end P521.Spec.HDOracle.Multi
