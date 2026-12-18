import HardenedWide

/-!
Multiple hardened siblings under a single parent. The strategy can ask
for XOF prefixes before, between, and after exposures. A tape entry pays
for one new sibling. Repeating an index reuses its answer, including a
rejection, even after the tape runs out.
-/

namespace P521.Spec.HDOracle.Multi

open scoped ENNReal

set_option exponentiation.threshold 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev Index := { i : Nat // 2^31 ≤ i ∧ i < 2^32 }

inductive Strategy where
  | done (bit : Bool)
  | ask (msg : Bytes) (len : Nat) (next : Bytes → Strategy)
  | reveal (i : Index) (next : Option Node → Strategy)

structure Setup where
  table : Profile
  strategy : Strategy
  tail : Index → Bytes

abbrev Cache := Index → Option (Option Node)
abbrev Fresh (α : Type) := Profile → List Bytes → Index → α → Profile × Option Node

-- The log records raw messages in reverse order. A request for a new
-- index beyond the budget ends the experiment with a false output.
def play {α : Type} (fresh : Fresh α) (s : Profile) (log : List Bytes)
    (cache : Cache) (coins : List α) : Strategy → Bool × List Bytes
  | .done bit => (bit, log)
  | .ask m len next =>
    play fresh s (m :: log) cache coins (next (s.expand m len))
  | .reveal i next =>
    match cache i with
    | some child => play fresh s log cache coins (next child)
    | none =>
      match coins with
      | [] => (false, log)
      | x :: xs =>
        let (t, child) := fresh s log i x
        play fresh t log (Function.update cache i (some child)) xs (next child)

abbrev Raw := Nat × Block 64
abbrev Balanced := Fin n × Fin (256^66/n) × Block 64

def encode (d : Secret) (x : Balanced) : Raw :=
  (balancedPrefix d.val x.1.val x.2.1.val, x.2.2)

def address (s : Profile) (d : Secret) (cc : Bytes) (i : Index) : Bytes :=
  query s "hd/hardened" [cc, be 66 d.val, be 4 i.val]

-- Each legal index has a distinct four-byte suffix, including when
-- two sibling requests share the same chain code.
theorem address_injective (s : Profile) (d : Secret) (cc : Bytes) :
    Function.Injective (address s d cc) := by
  intro i j eq
  simp only [address, query, Security.query, derive, List.foldl_cons, List.foldl_nil] at eq
  have frames := (Array.append_inj eq rfl).2
  unfold frame at frames
  have h := congrArg num (Array.append_inj frames (by simp [be])).2
  rw [Triple.num_be 4 _ i.property.2, Triple.num_be 4 _ j.property.2] at h
  exact Subtype.ext h

def deriveFresh (d : Secret) (cc : Bytes) (tail : Index → Bytes) : Fresh Raw :=
  fun s log i x =>
    let m := address s d cc i
    let stream : Stream := fun len => (be 66 x.1 ++ x.2.val ++ tail i).extract 0 len
    let t := if m ∈ log then s else program s m stream
    (t, privateChild t (d.val, cc) i.val)

def simulateFresh : Fresh Balanced :=
  fun s _ _ x => (s, expose x.1.val x.2.2.val)

private def Miss (pk : Bytes) (log : List Bytes) :=
  ∀ m ∈ log, ¬ IsLog pk (queryScalar m)

private def Agree (pk : Bytes) (s t : Profile) :=
  ∀ m, ¬ IsLog pk (queryScalar m) → s.expand m = t.expand m

private theorem target_log (s : Profile) (d : Secret) (cc : Bytes) (i : Index) :
    IsLog (packedParent d.val) (queryScalar (address s d cc i)) := by
  rw [address, hardened_queryScalar _ _ _ _ d.property.2]
  exact ⟨d.property.1, d.property.2, rfl⟩

private theorem fresh_agrees (s t : Profile) (d : Secret) (cc : Bytes)
    (tail : Index → Bytes) (i : Index) (x : Balanced) (log : List Bytes)
    (miss : Miss (packedParent d.val) log) (same : Agree (packedParent d.val) s t) :
    let out := deriveFresh d cc tail s log i (encode d x)
    Agree (packedParent d.val) out.1 t ∧ out.2 = expose x.1.val x.2.2.val := by
  have absent : address s d cc i ∉ log := fun h => miss _ h (target_log s d cc i)
  simp only [deriveFresh, ite_eq_right absent]
  constructor
  · intro m bad
    have ne : m ≠ address s d cc i := fun h => bad (h.symm ▸ target_log s d cc i)
    exact (ite_eq_right ne).trans (same m bad)
  · let r := prepared d.val x.1.val x.2.1.val x.2.2 (tail i)
    change privateChild (program s (address s d cc i) r) (d.val, cc) i.val = _
    rw [← prepared_output _ _ x.2.1.val _ (tail i) d.property.2 x.1.isLt x.2.1.isLt]
    simp only [privateChild, guard, ite_eq_left i.property.2, pure_bind, child,
      ge_iff_le, i.property.1, ite_true, address, split_program, independentChild]
    split <;> rfl

private theorem play_agrees (d : Secret) (cc : Bytes) (tail : Index → Bytes)
    (a : Strategy) (s t : Profile) (log : List Bytes) (cache : Cache)
    (xs : List Balanced) (same : Agree (packedParent d.val) s t) :
    let base := play simulateFresh t log cache xs a
    Miss (packedParent d.val) base.2 →
      Miss (packedParent d.val) log ∧
        play (deriveFresh d cc tail) s log cache (xs.map (encode d)) a = base := by
  induction a generalizing s log cache xs with
  | done => exact fun h => ⟨h, rfl⟩
  | ask m len next ih =>
    simp only [play]
    intro ok
    obtain ⟨miss, agree⟩ := ih (t.expand m len) s (m :: log) cache xs same ok
    rw [same m (miss m (by simp))]
    exact ⟨fun z h => miss z (List.mem_cons_of_mem _ h), agree⟩
  | reveal i next ih =>
    cases hc : cache i with
    | some c =>
      have h := ih c s log cache xs same
      cases xs <;> simp only [play, hc, List.map_nil, List.map_cons] <;> exact h
    | none =>
      cases xs with
      | nil => simp only [play, hc, List.map_nil]; exact fun h => ⟨h, trivial⟩
      | cons x xs =>
        simp only [play, hc, List.map_cons, simulateFresh]
        intro ok
        let c := expose x.1.val x.2.2.val
        let cache' := Function.update cache i (some c)
        have miss := (ih c s log cache' xs same ok).1
        obtain ⟨agree, child⟩ := fresh_agrees s t d cc tail i x log miss same
        rw [child]
        exact ih c _ log cache' xs agree ok

def real (w : Setup) (d : Secret) (cc : Bytes) (coins : List Raw) : Bool :=
  (play (deriveFresh d cc w.tail) w.table [] (fun _ => none) coins w.strategy).1

def baseline (w : Setup) (coins : List Balanced) : Bool × List Bytes :=
  play simulateFresh w.table [] (fun _ => none) coins w.strategy

def solve (w : Setup) (pk : Bytes) (coins : List Balanced) : Option Nat :=
  extractLog pk (baseline w coins).2

theorem solve_sound (w : Setup) (pk : Bytes) (coins : List Balanced) (k : Nat)
    (success : solve w pk coins = some k) : IsLog pk k :=
  extractLog_sound pk _ k success

theorem extract (w : Setup) (d : Secret) (cc : Bytes) (coins : List Balanced)
    (diff : real w d cc (coins.map (encode d)) ≠ (baseline w coins).1) :
    (solve w (packedParent d.val) coins).isSome := by
  by_contra no
  have miss : Miss (packedParent d.val) (baseline w coins).2 :=
    fun m mem found => no (extractLog_complete _ _ m mem found)
  exact diff (congrArg Prod.fst (play_agrees d cc w.tail w.strategy w.table w.table []
    (fun _ => none) coins (fun _ _ => rfl) miss).2)

open MeasureTheory

private theorem average_le {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (ε : ℝ≥0∞) (h : ∀ a, prEvent (f a) ≤ prEvent (g a) + ε) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + ε := by
  let : MeasurableSpace α := ⊤
  have eq (k : α → ProbComp Prop) :
      prEvent (mx >>= k) = ∫⁻ a, prEvent (k a) ∂𝒟[mx] := by
    simpa only [id_map] using prEvent_bind_eq_lintegral_of_discrete mx k id
  rw [eq, eq]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_left Measurable.of_discrete, lintegral_const]
  exact add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one mx))

private theorem average_gap {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (ε : ℝ≥0∞) (h : ∀ a, ENNReal.absDiff (prEvent (f a)) (prEvent (g a)) ≤ ε) :
    ENNReal.absDiff (prEvent (mx >>= f)) (prEvent (mx >>= g)) ≤ ε := by
  rw [ENNReal.absDiff_le_iff]
  exact ⟨average_le mx f g ε (fun a => (ENNReal.absDiff_le_iff.mp (h a)).1),
    average_le mx g f ε (fun a => (ENNReal.absDiff_le_iff.mp (h a)).2)⟩

local instance : NeZero n := ⟨by decide⟩
local instance : NeZero (256^66/n) := ⟨by decide⟩

def drawRaw : ProbComp Raw := do
  let c ← $ᵗ (Fin (256^64))
  let x ← $ᵗ Wide
  return (x.val, ⟨be 64 c.val, by simp [be]⟩)

def drawBalanced : ProbComp Balanced := do
  let c ← $ᵗ (Fin (256^64))
  let z ← $ᵗ (Fin n)
  let q ← $ᵗ (Fin (256^66/n))
  return (z, q, ⟨be 64 c.val, by simp [be]⟩)

private theorem draw_gap (d : Secret) (test : Raw → Bool) :
    ENNReal.absDiff Pr{let x ← drawRaw}[test x = true]
      Pr{let x ← drawBalanced}[test (encode d x) = true] ≤ prefixLoss := by
  simp only [drawRaw, drawBalanced, prEvent_norm]
  apply average_gap
  intro c
  let chain : Block 64 := ⟨be 64 c.val, by simp [be]⟩
  have h := prefix_gap (fun x => test (x, chain))
  rw [← balanced_uniform d.val d.property.2
    (fun x => ((fun i => test (i, chain)) ∘ expandBalanced) x.val = true)] at h
  simpa only [Function.comp_apply,expandBalanced_choice,encode] using h

def tape {α : Type} (draw : ProbComp α) : Nat → ProbComp (List α)
  | 0 => pure []
  | k+1 => do
    let x ← draw
    let xs ← tape draw k
    return x :: xs

-- Test the entire tape, allowing the strategy to choose later indices
-- as a function of all previously exposed children and oracle answers.
theorem tape_gap (d : Secret) (k : Nat) (test : List Raw → Bool) :
    ENNReal.absDiff Pr{let xs ← tape drawRaw k}[test xs = true]
      Pr{let xs ← tape drawBalanced k}[test (xs.map (encode d)) = true] ≤
      (k : ℝ≥0∞) * prefixLoss := by
  induction k generalizing test with
  | zero => simp [tape]
  | succ k ih =>
    simp only [tape, prEvent_norm, List.map_cons, Nat.cast_succ, add_mul, one_mul]
    refine (ENNReal.absDiff_triangle _
      Pr{let x ← drawRaw; let xs ← tape drawBalanced k}[
        test (x :: xs.map (encode d)) = true] _).trans ?_
    apply add_le_add
    · apply average_gap
      intro x
      exact ih (fun xs => test (x :: xs))
    · simp only [map_eq_bind_pure_comp]
      rw [OracleComp.prEvent_bind_bind_swap drawRaw,
        OracleComp.prEvent_bind_bind_swap drawBalanced]
      apply average_gap
      intro xs
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using
        draw_gap d (fun x => test (x :: xs.map (encode d)))

abbrev PublicSetup := (Bytes × Bytes) → ProbComp Setup

def experiment (keys : ProbComp Secret) (cc : Bytes) (setup : PublicSetup)
    (k : Nat) : ProbComp Bool := do
  let d ← keys
  let w ← setup (packedParent d.val, cc)
  let xs ← tape drawRaw k
  return real w d cc xs

-- The simulator receives only the parent xpub. Its second output is
-- the candidate discrete log recovered from its own oracle transcript.
def simulate (pub : Bytes × Bytes) (setup : PublicSetup) (k : Nat) :
    ProbComp (Bool × Option Nat) := do
  let w ← setup pub
  let xs ← tape drawBalanced k
  let (bit, log) := baseline w xs
  return (bit, extractLog pub.1 log)

theorem simulate_sound (pub : Bytes × Bytes) (setup : PublicSetup) (k : Nat)
    (bit : Bool) (candidate : Nat)
    (success : (bit, some candidate) ∈ support (simulate pub setup k)) :
    IsLog pub.1 candidate := by
  unfold simulate at success
  obtain ⟨w, _, hw⟩ := OracleComp.mem_support_bind_peel _ _ success
  obtain ⟨xs, _, hx⟩ := OracleComp.mem_support_bind_peel _ _ hw
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
  exact solve_sound w pub.1 xs candidate hx.2.symm

private def coupled (keys : ProbComp Secret) (cc : Bytes) (setup : PublicSetup)
    (k : Nat) : ProbComp (Bool × Bool × Option Nat) := do
  let d ← keys
  let w ← setup (packedParent d.val, cc)
  let xs ← tape drawBalanced k
  return (real w d cc (xs.map (encode d)), (baseline w xs).1, solve w (packedParent d.val) xs)

private theorem balanced_gap (keys : ProbComp Secret) (cc : Bytes) (setup : PublicSetup)
    (k : Nat) :
    let exp := coupled keys cc setup k
    ENNReal.absDiff Pr{let b ← exp}[b.1 = true] Pr{let b ← exp}[b.2.1 = true] ≤
      Pr{let b ← exp}[b.2.2.isSome] := by
  intro exp
  have bound : Pr{let b ← exp}[b.1 ≠ b.2.1] ≤ Pr{let b ← exp}[b.2.2.isSome] := by
    unfold exp coupled
    apply prEvent_bind_mono_of_forall_le
    intro d
    apply prEvent_bind_mono_of_forall_le
    intro w
    apply prEvent_bind_mono_of_forall_le
    intro xs
    simp only [prEvent_pure]
    split
    · rename_i h
      rw [ite_eq_left (extract w d cc xs h)]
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

-- Only the prefix bias scales with the number of distinct siblings.
-- All pre-exposure and post-exposure queries feed a single extractor.
theorem hardened_130 (keys : ProbComp Secret) (cc : Bytes) (setup : PublicSetup)
    (k : Nat) :
    let sim := keys >>= fun d => simulate (packedParent d.val, cc) setup k
    ENNReal.absDiff Pr{let bit ← experiment keys cc setup k}[bit = true]
      Pr{let b ← sim}[b.1 = true] ≤
      (k : ℝ≥0∞) * prefixLoss + Pr{let b ← sim}[b.2.isSome] := by
  intro sim
  refine (ENNReal.absDiff_triangle _
    Pr{let b ← coupled keys cc setup k}[b.1 = true] _).trans ?_
  apply add_le_add
  · simp only [experiment, coupled, prEvent_norm]
    apply average_gap
    intro d
    apply average_gap
    intro w
    exact tape_gap d k (real w d cc)
  · simpa only [sim, simulate, coupled, solve, prEvent_norm] using balanced_gap keys cc setup k

end P521.Spec.HDOracle.Multi
