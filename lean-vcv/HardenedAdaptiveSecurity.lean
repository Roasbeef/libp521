import HardenedAdaptive
import HardenedSecurity

/-!
The adaptive experiment makes one choice of hardened index, then exposes
the full (possibly rejected) private child. Disagreement implies a
discrete-log solution from the simulated experiment's complete transcript,
including pre-exposure queries. It does not address multiple exposures,
general derived-key oracle composition, or real SHAKE256 security.
-/

open scoped ENNReal

namespace P521.Spec.HDOracle

set_option exponentiation.threshold 2048

structure AdaptiveWorld where
  table : Profile
  adversary : (Bytes × Bytes) → PickProbe
  z : Fin n
  quotient : Fin (256^66/n)
  chain : Block 64
  tail : Bytes

def AdaptiveWorld.baseline (w : AdaptiveWorld) (pub : Bytes × Bytes) : Bool × List Bytes :=
  adaptiveBaseline w.table w.adversary pub w.z.val w.chain

def AdaptiveWorld.solve (w : AdaptiveWorld) (pub : Bytes × Bytes) : Option Nat :=
  extractLog pub.1 (w.baseline pub).2

theorem AdaptiveWorld.solve_sound (w : AdaptiveWorld) (pub : Bytes × Bytes) (k : Nat)
    (success : w.solve pub = some k) : IsLog pub.1 k :=
  extractLog_sound pub.1 (w.baseline pub).2 k success

def adaptiveExperiment (keys : ProbComp Secret) (cc : Bytes)
    (setup : (Bytes × Bytes) → ProbComp AdaptiveWorld) : ProbComp (Bool × Bool × Bool) := do
  let x ← keys
  let pub := (packedParent x.val,cc)
  let w ← setup pub
  return (adaptiveHard w.table w.adversary x.val cc w.z.val w.quotient.val w.chain w.tail,
    (w.baseline pub).1,(w.solve pub).isSome)

theorem adaptive_advantage (keys : ProbComp Secret) (cc : Bytes)
    (setup : (Bytes × Bytes) → ProbComp AdaptiveWorld) :
    ENNReal.absDiff
      Pr{let b ← adaptiveExperiment keys cc setup}[b.1 = true]
      Pr{let b ← adaptiveExperiment keys cc setup}[b.2.1 = true] ≤
      Pr{let b ← adaptiveExperiment keys cc setup}[b.2.2 = true] := by
  let exp := adaptiveExperiment keys cc setup
  have bound : Pr{let b ← exp}[b.1 ≠ b.2.1] ≤ Pr{let b ← exp}[b.2.2 = true] := by
    unfold exp adaptiveExperiment
    apply prEvent_bind_mono_of_forall_le
    intro d
    apply prEvent_bind_mono_of_forall_le
    intro w
    simp only [prEvent_pure]
    split
    · rename_i h
      have got := adaptive_extract w.table w.adversary d.val cc w.z.val w.quotient.val
        w.chain w.tail d.property.2 d.property.1 w.z.isLt w.quotient.isLt h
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

end P521.Spec.HDOracle

open Lean Elab Command in
run_cmd do
  for name in [``P521.Spec.HDOracle.AdaptiveWorld.solve_sound, ``P521.Spec.HDOracle.adaptive_advantage] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
