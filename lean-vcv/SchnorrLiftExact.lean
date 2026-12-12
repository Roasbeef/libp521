import SchnorrPrefixUniform

/-! Forward transport: reducing a reweighted wide XOF reply gives
exactly the scalar that determined it. The lengths used by public
probes do not change this correlation or require resampling. -/
namespace P521.Spec.SchnorrRoute

open OracleComp UniformPreimage Security

noncomputable section

set_option maxRecDepth 6000

local instance : NeZero n := ⟨by decide⟩
local instance : SampleableType (ZMod n) := SampleableType.ofFintype _

theorem reduce_lift_at (c : ZMod n) :
    reducedChallenge <$> liftChallenge c =ᵈ (pure c : ProbComp (ZMod n)) := by
  unfold liftChallenge sampleUniformPreimage
  simp only [Functor.map_map]
  have constant : (fun p : Preimage reducedChallenge c => reducedChallenge p.val) =
      (fun _ => c) := funext Subtype.property
  rw [constant]
  exact OracleComp.EvalDistEq.map_const _ _

theorem reduce_uniformLift :
    reducedChallenge <$> uniformLift =ᵈ ($ᵗ ZMod n : ProbComp (ZMod n)) := by
  unfold uniformLift
  rw [map_bind]
  exact (EvalDistEq.bind_right ($ᵗ ZMod n) reduce_lift_at).trans
    (by rw [bind_pure])

theorem reduce_liftRaw (tail : Nat) :
    (fun r : Raw tail => reducedChallenge r.1) <$> liftRaw tail =ᵈ ($ᵗ ZMod n : ProbComp (ZMod n)) := by
  unfold liftRaw
  rw [map_bind]
  refine (EvalDistEq.bind_right uniformLift (g := fun u => pure (reducedChallenge u)) ?_).trans ?_
  · intro u
    simp only [Functor.map_map]
    exact OracleComp.EvalDistEq.map_const _ _
  · rw [bind_pure_comp]
    exact reduce_uniformLift

end
end P521.Spec.SchnorrRoute
