import HardenedExtraction
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
A search reduction for one exposed hardened child in the balanced
three-field game. A sample can include the independent ideal XOF table,
child scalar, chain code, quotient and post-162-byte stream tail. To
interpret this as the balanced random-oracle experiment, use uniform
independent draws for the scalar, chain code and quotient. The theorem
itself compares exactly the two computations below, without assuming a
bound on discrete-log search or modeling concrete SHAKE as ideal.
-/

open scoped ENNReal

namespace P521.Spec.HDOracle

set_option exponentiation.threshold 2048

abbrev Secret := { d : Nat // 0 < d ∧ d < n }

structure HardWorld where
  table : Profile
  adversary : (Bytes × Bytes) → Option Node → Probe
  z : Fin n
  quotient : Fin (256^98/n)
  chain : Block 64
  tail : Bytes

def HardWorld.baseline (w : HardWorld) (pub : Bytes × Bytes) : Bool × List Bytes :=
  hardBaseline w.table w.adversary pub w.z.val w.chain

def HardWorld.solve (w : HardWorld) (pub : Bytes × Bytes) : Option Nat :=
  extractLog pub.1 (w.baseline pub).2

theorem HardWorld.solve_sound (w : HardWorld) (pub : Bytes × Bytes)
    (k : Nat) (success : w.solve pub = some k) : IsLog pub.1 k :=
  extractLog_sound pub.1 (w.baseline pub).2 k success

-- Setup can depend on xpub but gets neither the original parent scalar
-- nor anything derived from the secret hardened tweak.
def hardExperiment (keys : ProbComp Secret) (cc : Bytes) (i : Nat)
    (setup : (Bytes × Bytes) → ProbComp HardWorld) : ProbComp (Bool × Bool × Bool) := do
  let x ← keys
  let pub := (packedParent x.val,cc)
  let w ← setup pub
  return (hardGame w.table w.adversary x.val cc i w.z.val w.quotient.val w.chain w.tail,
    (w.baseline pub).1, (w.solve pub).isSome)

theorem hardened_advantage (keys : ProbComp Secret) (cc : Bytes) (i : Nat)
    (setup : (Bytes × Bytes) → ProbComp HardWorld) (hard : 2^31 ≤ i) (legal : i < 2^32) :
    ENNReal.absDiff
      Pr{let b ← hardExperiment keys cc i setup}[b.1 = true]
      Pr{let b ← hardExperiment keys cc i setup}[b.2.1 = true] ≤
      Pr{let b ← hardExperiment keys cc i setup}[b.2.2 = true] := by
  let exp := hardExperiment keys cc i setup
  have bound : Pr{let b ← exp}[b.1 ≠ b.2.1] ≤ Pr{let b ← exp}[b.2.2 = true] := by
    unfold exp hardExperiment
    apply prEvent_bind_mono_of_forall_le
    intro d
    apply prEvent_bind_mono_of_forall_le
    intro w
    simp only [prEvent_pure]
    split
    · rename_i h
      have got := hardened_extract w.table w.adversary d.val cc i w.z.val w.quotient.val
        w.chain w.tail d.property.2 d.property.1 hard legal w.z.isLt w.quotient.isLt h
      have ok : (w.solve (packedParent d.val,cc)).isSome = true := got
      rw [ite_eq_left ok]
    · exact zero_le
  rw [ENNReal.absDiff_le_iff]
  constructor
  · refine le_trans ?_ (add_le_add le_rfl bound)
    apply prEvent_le_prEvent_add_prEvent_of_imp
    intro b hb equal
    exact (Classical.not_not.mp equal).symm.trans hb
  · refine le_trans ?_ (add_le_add le_rfl bound)
    apply prEvent_le_prEvent_add_prEvent_of_imp
    intro b hb equal
    exact (Classical.not_not.mp equal).trans hb

-- These are not ad hoc shaped responses. In the complete wide
-- residue blocks, drawing the exposed child and quotient independently
-- gives the same uniform prefix as direct sampling of the raw bytes.
local instance : NeZero n := ⟨by decide⟩
local instance : NeZero (256^98/n) := ⟨by decide⟩
local instance : NeZero (n*(256^98/n)) := ⟨by decide⟩

theorem balanced_uniform (d : Nat) (hd : d < n) (p : FullBlocks → Prop) :
    Pr{let z ← $ᵗ (Fin n); let q ← $ᵗ (Fin (256^98/n))}[p (balancedChoice d z q)] =
    Pr{let raw ← $ᵗ FullBlocks}[p raw] := by
  apply SampleableType.prEvent_uniformSample_pair_of_bijective
  constructor
  · intro ⟨z,q⟩ ⟨z',q'⟩ h
    simpa only [Function.uncurry_apply_pair, balanced_parts_choice _ hd] using
      congrArg (balancedParts d) h
  · intro x
    exact ⟨balancedParts d x,balanced_choice_parts d hd x⟩

end P521.Spec.HDOracle

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HDOracle.HardWorld.solve_sound, ``P521.Spec.HDOracle.hardened_advantage,
      ``P521.Spec.HDOracle.balanced_uniform] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
