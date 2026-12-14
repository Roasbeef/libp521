import MasterExact
import HardenedDLog
import SchnorrUniform

/-!
The master expansion supplies a 66-byte integer and a 64-byte chain
code. Fix the chain code and sample the integer independently. This
models a fresh draw, without modeling seed search or raw probes at the
master address. The scalar test can observe rejection.
-/
namespace P521.Spec.HDOracle.Multi

open SchnorrCurve OracleComp Security DiffieHellman
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

local instance : Nonempty Parent := ⟨⟨1,one_ne_zero⟩⟩
local instance : SampleableType Parent := SampleableType.ofFintype _
local instance : SampleableType Scalar := SampleableType.ofFintype _
local instance : MeasurableSpace Scalar := ⊤
local instance : MeasurableSpace Bool := ⊤

def root (d : Scalar) : Option Secret :=
  if h : d = 0 then none else some (parentSecret ⟨d,h⟩)

def serialize (cc : Block 64) (d : Secret) : HD.Wire := (be 66 d.val,cc.val)

/-- Invalid lengths return no key and require no expansion. A valid
    seed uses exactly the supplied prefix and suffix, including zero. -/
theorem master_wire (sp : Profile) (seed : Bytes) (out : Option HD.Wire)
    (trace : Triple.masterTrace sp seed out) (x : Wide) (cc : Block 64)
    (answer : 32 ≤ seed.size ∧ seed.size ≤ 64 →
      derive sp 130 "hd/master" [seed] = be 66 x.val ++ cc.val) :
    out = if 32 ≤ seed.size ∧ seed.size ≤ 64 then
        (root (reducedChallenge x)).map (serialize cc) else none := by
  rw [(HD.master_exact _ _ _ trace).1]
  by_cases length : 32 ≤ seed.size ∧ seed.size ≤ 64
  · have size : (be 66 x.val).size = 66 := by simp [be]
    have front := Array.extract_append_left (as := be 66 x.val) (bs := cc.val)
    rw [Array.extract_size,size] at front
    have back := Array.extract_append_right (as := be 66 x.val) (bs := cc.val) (i := cc.val.size)
    rw [Array.extract_size,size,cc.property] at back
    have parts : split sp "hd/master" [seed] = ((reducedChallenge x).val,cc.val) := by
      rw [split,answer length,front,back,Triple.num_be _ _ x.isLt,reducedChallenge_eq,
        ZMod.val_natCast]
    have zero : (reducedChallenge x).val = 0 ↔ reducedChallenge x = 0 :=
      ⟨fun h => ZMod.val_injective _ (by simpa using h),fun h => by simp [h]⟩
    by_cases z : reducedChallenge x = 0 <;>
      simp [master,length,parts,guard,zero,z,root,serialize,parentSecret,HD.wire]
  · simp [master,length,guard]

private theorem omit_zero (f : Scalar → ProbComp Bool) :
    ENNReal.absDiff Pr{let b ← ($ᵗ Scalar) >>= f}[b = true]
      Pr{let b ← ($ᵗ Parent) >>= fun d => f d.val}[b = true] ≤ 1 / (n : ℝ≥0∞) := by
  have eq := split_average (0 : Scalar) f
  rw [ZMod.card] at eq
  have nz : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast prime_n.ne_zero
  rw [ENNReal.absDiff_le_iff]
  constructor
  · apply (ENNReal.mul_le_mul_iff_right nz (by simp)).mp
    rw [mul_add,ENNReal.mul_div_cancel nz (by simp)]
    exact (le_self_add.trans_eq eq).trans (add_le_add le_rfl (prEvent_le_one _))
  · apply (ENNReal.mul_le_mul_iff_right nz (by simp)).mp
    rw [mul_add,ENNReal.mul_div_cancel nz (by simp)]
    exact (le_self_add.trans_eq eq.symm).trans (add_le_add le_rfl (prEvent_le_one _))

/-- The continuation may distinguish rejection from every successful
    key. The wide draw and the zero test incur separate losses. -/
theorem master_gap (test : Option Secret → ProbComp Bool) :
    ENNReal.absDiff
      Pr{let b ← (reducedChallenge <$> ($ᵗ Wide)) >>= fun d => test (root d)}[b = true]
      Pr{let b ← parents >>= fun d => test (some d)}[b = true] ≤
      drawEpsilon + 1 / (n : ℝ≥0∞) := by
  let f := fun d => test (root d)
  let a := (reducedChallenge <$> ($ᵗ Wide)) >>= f
  let b := ($ᵗ Scalar) >>= f
  have tv : measureETVDist a b ≤ drawEpsilon :=
    (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans_eq challenge_tv
  refine (ENNReal.absDiff_triangle _ Pr{let y ← b}[y = true] _).trans (add_le_add ?_ ?_)
  · rw [ENNReal.absDiff_le_iff]
    exact ⟨(prEvent_le_prEvent_add_measureETVDist a b (· = true) Measurable.of_discrete).trans
        (add_le_add le_rfl tv),
      (prEvent_le_prEvent_add_measureETVDist b a (· = true) Measurable.of_discrete).trans
        (add_le_add le_rfl ((measureETVDist_comm b a).trans_le tv))⟩
  · have success : (fun d : Parent => f d.val) = fun d => test (some (parentSecret d)) := by
      funext d
      simp only [f,root,d.property,↓reduceDIte]
    have h := omit_zero f
    rw [success] at h
    simpa only [parents,map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind,b] using h

/-- The serialized constructor rejects exactly the multiples of the
    group order. This includes one extra multiple in the final partial block
    without assuming that the reduced scalar is uniform. -/
theorem master_reject (seed : Bytes) (cc : Block 64)
    (length : 32 ≤ seed.size ∧ seed.size ≤ 64)
    (out : Wide → Option HD.Wire)
    (runs : ∀ x, ∃ sp, Triple.masterTrace sp seed (out x) ∧
      derive sp 130 "hd/master" [seed] = be 66 x.val ++ cc.val) :
    Pr{let x ← $ᵗ Wide}[out x = none] =
      ((256^66 / n + 1 : Nat) : ℝ≥0∞) / (256^66 : Nat) := by
  have reject : (fun x => out x = none) = fun x : Wide => x.val % n = 0 := by
    funext x
    obtain ⟨sp,trace,answer⟩ := runs x
    rw [master_wire sp seed _ trace x cc (fun _ => answer),ite_eq_left length,
      reducedChallenge_eq]
    by_cases h : (x.val : Scalar) = 0
    · simp [root,h,← Nat.dvd_iff_mod_eq_zero,(ZMod.natCast_eq_zero_iff _ _).mp h]
    · simp [root,h,← Nat.dvd_iff_mod_eq_zero,← ZMod.natCast_eq_zero_iff]
  rw [reject]
  exact wide_zero

/-- A caller that observes the serialized result, including failure,
    can use any randomized test after the constructor returns. -/
theorem master_wire_gap (seed : Bytes) (cc : Block 64)
    (length : 32 ≤ seed.size ∧ seed.size ≤ 64)
    (out : Wide → Option HD.Wire)
    (runs : ∀ x, ∃ sp, Triple.masterTrace sp seed (out x) ∧
      derive sp 130 "hd/master" [seed] = be 66 x.val ++ cc.val)
    (test : Option HD.Wire → ProbComp Bool) :
    ENNReal.absDiff Pr{let b ← ($ᵗ Wide) >>= fun x => test (out x)}[b = true]
      Pr{let b ← parents >>= fun d => test (some (serialize cc d))}[b = true] ≤
      drawEpsilon + 1 / (n : ℝ≥0∞) := by
  have eq : out = fun x => (root (reducedChallenge x)).map (serialize cc) := by
    funext x
    obtain ⟨sp,trace,answer⟩ := runs x
    exact (master_wire sp seed _ trace x cc (fun _ => answer)).trans (ite_eq_left length)
  rw [eq]
  simpa only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,Option.map_some]
    using master_gap (fun result => test (result.map (serialize cc)))

/-- No exposure is made if the sampled master scalar is zero. -/
def exposeSiblings (cc : Block 64) (setup : PublicSetup) (k : Nat) : Option Secret → ProbComp Bool
  | none => pure false
  | some d => experiment (pure d) cc.val setup k

theorem master_hardened (cc : Block 64) (setup : PublicSetup) (k : Nat) :
    let real := (reducedChallenge <$> ($ᵗ Wide)) >>= fun d => exposeSiblings cc setup k (root d)
    let sim := parents >>= fun d => simulate (packedParent d.val,cc.val) setup k
    ENNReal.absDiff Pr{let b ← real}[b = true] Pr{let b ← sim}[b.1 = true] ≤
      (drawEpsilon + 1 / (n : ℝ≥0∞)) + ((k : ℝ≥0∞) * prefixLoss +
        Pr{let ok ← dlogExperiment generator (solver cc.val setup k)}[ok = true]) := by
  intro real sim
  have gap := master_gap (exposeSiblings cc setup k)
  have same : (parents >>= fun d => exposeSiblings cc setup k (some d)) =
      experiment parents cc.val setup k := by
    simp only [exposeSiblings,experiment,pure_bind]
  rw [same] at gap
  exact (ENNReal.absDiff_triangle _ _ _).trans
    (add_le_add gap (hardened_dlog cc.val setup k))

end
end P521.Spec.HDOracle.Multi
