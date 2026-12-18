import HardenedAdaptiveSecurity
import P521WideChallenge

open scoped ENNReal
namespace P521.Spec.HDOracle

set_option exponentiation.threshold 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private theorem draw_count (k : Nat) [NeZero k] (test : Nat → Bool) :
    Pr{let x ← $ᵗ (Fin k)}[test x.val = true] = (Security.hits k test : ℝ≥0∞) / k := by
  rw [SampleableType.prEvent_uniformSample,Fintype.card_fin]
  have count : (Finset.univ.filter fun x : Fin k => test x.val = true).card =
      Security.hits k test := by
    let xs := (List.finRange k).filter (fun x => test x.val)
    have same : Finset.univ.filter (fun x : Fin k => test x.val = true) = xs.toFinset := by
      ext x
      simp [xs]
    rw [same,List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
    simp only [Security.hits,← List.countP_eq_length_filter]
    have vals : (List.finRange k).map Fin.val = List.range k := by
      apply List.ext_getElem <;> simp
    change List.countP (test ∘ Fin.val) (List.finRange k) = _
    rw [← List.countP_map, vals]
  rw [count]

private theorem ratios (a b c x y : Nat) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y*a ≤ x*b + y*c) :
    (a : ℝ≥0∞) / x ≤ (b : ℝ≥0∞) / y + (c : ℝ≥0∞) / x := by
  have nx : (x : ℝ≥0∞) ≠ 0 := by exact_mod_cast hx
  have ny : (y : ℝ≥0∞) ≠ 0 := by exact_mod_cast hy
  apply (ENNReal.div_le_iff nx (by simp)).mpr
  rw [add_mul, ENNReal.div_mul_cancel nx (by simp)]
  apply (ENNReal.mul_le_mul_iff_left ny (by simp)).mp
  rw [add_mul,mul_right_comm _ (x : ℝ≥0∞),ENNReal.div_mul_cancel ny (by simp)]
  rw [mul_comm _ (y : ℝ≥0∞),mul_comm _ (x : ℝ≥0∞),mul_comm (c : ℝ≥0∞)]
  exact_mod_cast h

local instance : NeZero n := ⟨by decide⟩
local instance : NeZero (256^66/n) := ⟨by decide⟩
local instance : NeZero (n*(256^66/n)) := ⟨by decide⟩

abbrev Wide := Fin (256^66)

noncomputable def prefixLoss : ℝ≥0∞ :=
  ((256^66 % n : Nat) : ℝ≥0∞) / (256^66 : Nat)

-- The low 521 bits encode either zero or n on rejection.
theorem wide_zero :
    Pr{let x ← $ᵗ Wide}[x.val % 2^521 % n = 0] = 2 / (2^521 : Nat) := by
  have law := Security.low521_uniform.prEvent_eq (fun x => x.val % n = 0)
  rw [prEvent_map] at law
  refine law.trans ?_
  have hit (m : Nat) (pos : 0 < m) : Security.hits m (· == 0) = 1 := by
    rw [Security.hits,← List.count_eq_countP]
    exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr pos)
  have count := draw_count (2^521) (fun x => x % n == 0)
  rw [Security.residue_hits _ n (by decide : 0 < n) (· == 0),hit n (by decide : 0 < n),
    hit _ (by decide),Nat.mul_one] at count
  simpa only [beq_iff_eq,show 2^521 / n + 1 = 2 by decide,Nat.cast_ofNat] using count

theorem prefix_gap (test : Nat → Bool) :
    ENNReal.absDiff Pr{let x ← $ᵗ Wide}[test x.val = true]
      Pr{let x ← $ᵗ FullBlocks}[(test ∘ expandBalanced) x.val = true] ≤ prefixLoss := by
  obtain ⟨left,right,_⟩ := balanced_prefix_bias test
  rw [draw_count,draw_count,ENNReal.absDiff_le_iff]
  refine ⟨ratios _ _ _ _ _ (by decide) (by decide) left,?_⟩
  unfold prefixLoss
  rw [ENNReal.div_add_div_same,← Nat.cast_add]
  have h := ratios _ _ 0 _ _ (by decide : n*(256^66/n) ≠ 0)
    (by decide : 256^66 ≠ 0)
    (show 256^66 * Security.hits (n*(256^66/n)) (test ∘ expandBalanced) ≤
      n*(256^66/n) * (Security.hits (256^66) test + 256^66 % n) + 256^66*0 by
        rw [Nat.mul_add,Nat.mul_zero,Nat.add_zero]; exact right)
  simpa only [Nat.cast_zero,ENNReal.zero_div,add_zero] using h


-- The adversary and the rest of the XOF stream may depend on the
-- public node. The fresh 66-byte prefix is sampled after setup.
structure WideWorld where
  table : Profile
  adversary : (Bytes × Bytes) → PickProbe
  chain : Block 64
  tail : Bytes

def WideWorld.play (w : WideWorld) (d : Nat) (cc : Bytes) (x : Nat) : Bool :=
  let (r,pre) := choose w.table (w.adversary (packedParent d,cc))
  let addr := query w.table "hd/hardened" [cc,be 66 d,be 4 r.index]
  let answer : Stream := fun len => (be 66 x ++ w.chain.val ++ w.tail).extract 0 len
  let table := if addr ∈ pre then w.table else program w.table addr answer
  (run table (r.after (privateChild table (d,cc) r.index))).1

private theorem balanced_play (w : WideWorld) (d : Secret) (cc : Bytes)
    (z : Fin n) (q : Fin (256^66/n)) :
    w.play d.val cc (expandBalanced (balancedChoice d.val z q).val) =
      adaptiveHard w.table w.adversary d.val cc z.val q.val w.chain w.tail := by
  rw [expandBalanced_choice]
  unfold WideWorld.play adaptiveHard
  dsimp only
  split <;> rfl

def WideWorld.balance (w : WideWorld) : ProbComp AdaptiveWorld := do
  let z ← $ᵗ (Fin n)
  let q ← $ᵗ (Fin (256^66/n))
  return ⟨w.table,w.adversary,z,q,w.chain,w.tail⟩

theorem wide_step (w : WideWorld) (d : Secret) (cc : Bytes) :
    ENNReal.absDiff Pr{let x ← $ᵗ Wide}[w.play d.val cc x.val = true]
      Pr{let b ← w.balance}[
        adaptiveHard b.table b.adversary d.val cc b.z.val b.quotient.val b.chain b.tail = true] ≤
      prefixLoss := by
  have h := prefix_gap (w.play d.val cc)
  rw [← balanced_uniform d.val d.property.2 (fun x => (w.play d.val cc ∘ expandBalanced) x.val = true)] at h
  simpa only [WideWorld.balance,bind_assoc,prEvent_norm,Function.comp_apply,balanced_play] using h

open MeasureTheory
private theorem after_draw {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : β → Prop) (q : γ → Prop)
    (h : ∀ a, Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y] + prefixLoss) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[q y] + prefixLoss := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete,prEvent_bind_eq_lintegral_of_discrete]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_left Measurable.of_discrete,lintegral_const]
  exact add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one mx))

def wideExperiment (keys : ProbComp Secret) (cc : Bytes)
    (setup : (Bytes × Bytes) → ProbComp WideWorld) : ProbComp Bool := do
  let d ← keys
  let w ← setup (packedParent d.val,cc)
  let x ← $ᵗ Wide
  return w.play d.val cc x.val

-- Charge the omitted low-bit values once, even when the adversary
-- observes many prefixes of the same hardened address.
theorem adaptive_wide_advantage (keys : ProbComp Secret) (cc : Bytes)
    (setup : (Bytes × Bytes) → ProbComp WideWorld) :
    let sim := adaptiveExperiment keys cc (fun pub => setup pub >>= WideWorld.balance)
    ENNReal.absDiff Pr{let b ← wideExperiment keys cc setup}[b = true]
      Pr{let b ← sim}[b.2.1 = true] ≤
      prefixLoss + Pr{let b ← sim}[b.2.2 = true] := by
  intro sim
  refine (ENNReal.absDiff_triangle _ Pr{let b ← sim}[b.1 = true] _).trans ?_
  refine add_le_add ?_ (adaptive_advantage keys cc _)
  rw [ENNReal.absDiff_le_iff]
  unfold sim adaptiveExperiment wideExperiment
  constructor
  · apply after_draw
    intro d
    simp only [bind_assoc]
    apply after_draw
    intro w
    simpa only [prEvent_norm] using (ENNReal.absDiff_le_iff.mp (wide_step w d cc)).1
  · apply after_draw
    intro d
    simp only [bind_assoc]
    apply after_draw
    intro w
    simpa only [prEvent_norm] using (ENNReal.absDiff_le_iff.mp (wide_step w d cc)).2

-- Give the chain code its own uniform 64 bytes, independent of the
-- table, the probe strategy, and the 66-byte prefix in wideExperiment.
structure PublicSetup where
  table : Profile
  adversary : (Bytes × Bytes) → PickProbe
  tail : Bytes

def freshChain (setup : (Bytes × Bytes) → ProbComp PublicSetup)
    (pub : Bytes × Bytes) : ProbComp WideWorld := do
  let w ← setup pub
  let c ← $ᵗ (Fin (256^64))
  return ⟨w.table,w.adversary,⟨be 64 c.val,by simp [be]⟩,w.tail⟩

theorem hardened_130 (keys : ProbComp Secret) (cc : Bytes)
    (setup : (Bytes × Bytes) → ProbComp PublicSetup) :
    let sim := adaptiveExperiment keys cc (fun pub => freshChain setup pub >>= WideWorld.balance)
    ENNReal.absDiff Pr{let b ← wideExperiment keys cc (freshChain setup)}[b = true]
      Pr{let b ← sim}[b.2.1 = true] ≤
      prefixLoss + Pr{let b ← sim}[b.2.2 = true] :=
  adaptive_wide_advantage keys cc (freshChain setup)

theorem prefixLoss_lt : prefixLoss < (2 : ℝ≥0∞)⁻¹ ^ 262 := by
  unfold prefixLoss
  rw [← ENNReal.inv_pow, ENNReal.div_lt_iff (by simp) (by simp)]
  rw [mul_comm,← div_eq_mul_inv,ENNReal.lt_div_iff_mul_lt (by simp) (by simp)]
  exact_mod_cast (balanced_prefix_bias (fun _ => false)).2.2

end P521.Spec.HDOracle
