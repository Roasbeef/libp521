import MasterGuess

/-!
A raw probe can read the master expansion used to create the parent.
Before such a probe, programming that address cannot change the public
transcript. A hardened child call may itself write to the table, so we
also need the two writes to commute.
-/
namespace P521.Spec.HDOracle.Multi

open OracleComp SchnorrCurve DiffieHellman
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

def masterAddr (s : Profile) (seed : Bytes) := query s "hd/master" [seed]

theorem other_label (s : Profile) (seed : Bytes) (label : String) (xs : List Bytes)
    (size : (text label).size < 2^64) (ne : label ≠ "hd/master") :
    query s label xs ≠ masterAddr s seed := by
  intro h
  exact ne (Security.domain_inj size (by decide : (text "hd/master").size < 2^64)
    (by decide : 130 < 2^64) (by decide : 130 < 2^64) h).1

private theorem distinct (s : Profile) (seed : Bytes) (xs : List Bytes) :
    query s "hd/hardened" xs ≠ masterAddr s seed :=
  other_label s seed _ xs (by decide) (by decide)

private theorem commute (s : Profile) (a b : Bytes) (r t : Stream) (ne : a ≠ b) :
    program (program s b t) a r = program (program s a r) b t := by
  unfold program
  congr 1
  funext m
  by_cases h : m = a
  · simp [h,ne]
  · simp [h]

private theorem same_child (s : Profile) (seed : Bytes) (r : Stream)
    (parent : HD.Wire) (i : Index) :
    childBytes (program s (masterAddr s seed) r) parent i = childBytes s parent i := by
  have same (xs : List Bytes) :
      split (program s (masterAddr s seed) r) "hd/hardened" xs = split s "hd/hardened" xs := by
    rw [split_decode,split_decode]
    change decode ((if query s "hd/hardened" xs = masterAddr s seed then r else
      s.expand (query s "hd/hardened" xs)) 130) = _
    rw [ite_eq_right (distinct s seed xs)]
    rfl
  rw [childBytes,childBytes,same]

private theorem next_table (s : Profile) (seed : Bytes) (r : Stream)
    (parent : HD.Wire) (tail : Index → Bytes) (log : List Bytes) (i : Index) (x : Raw) :
    let fresh := wireFresh parent tail
    let step := fresh s log i x
    fresh (program s (masterAddr s seed) r) log i x =
      (program step.1 (masterAddr step.1 seed) r,step.2) := by
  let fields := [parent.2,parent.1,be 4 i.val]
  let m := query s "hd/hardened" fields
  have address : query (program s (masterAddr s seed) r) "hd/hardened" fields = m := rfl
  dsimp only [wireFresh]
  rw [address]
  by_cases h : m ∈ log
  · rw [ite_eq_left h,ite_eq_left h,same_child]
  · rw [ite_eq_right h,ite_eq_right h,commute _ _ _ _ _ (distinct s seed fields)]
    exact congrArg (fun b => (_,decodedChild b)) (same_child _ seed r parent i)

/-- The log is from the game without a programmed master. It can
    therefore be fixed before drawing a secret seed. -/
theorem until_probe (parent : HD.Wire) (tail : Index → Bytes)
    (seed : Bytes) (r : Stream) (a : Strategy) (s : Profile)
    (log : List Bytes) (cache : Cache) (xs : List Raw) :
    let fresh := wireFresh parent tail
    let normal := play fresh s log cache xs a
    masterAddr s seed ∉ normal.2 →
      masterAddr s seed ∉ log ∧
      play fresh (program s (masterAddr s seed) r) log cache xs a = normal := by
  induction a generalizing s log cache xs with
  | done bit => exact fun h => ⟨h,rfl⟩
  | ask m len next ih =>
    simp only [play]
    intro miss
    obtain ⟨clean,eq⟩ := ih (s.expand m len) s (m :: log) cache xs miss
    have ne : m ≠ masterAddr s seed := fun h => clean (List.mem_cons.mpr (.inl h.symm))
    have answer : (program s (masterAddr s seed) r).expand m = s.expand m :=
      ite_eq_right ne
    rw [answer]
    exact ⟨fun h => clean (List.mem_cons_of_mem _ h),eq⟩
  | reveal i next ih =>
    cases hit : cache i with
    | some result =>
      cases xs <;> simp only [play,hit] <;> exact ih result _ _ _ _
    | none =>
      cases xs with
      | nil => exact fun h => by simpa only [play,hit,and_true] using h
      | cons x xs =>
        simp only [play,hit]
        rw [next_table]
        let step := wireFresh parent tail s log i x
        have addr : masterAddr step.1 seed = masterAddr s seed := by
          unfold step wireFresh
          dsimp only
          split <;> rfl
        rw [← addr]
        exact ih step.2 step.1 log (Function.update cache i (some step.2)) xs

-- The setup receives the xpub before the independent seed draw. It
-- cannot tailor its strategy, table or random tape to that secret.
structure Opening where
  x : Wide
  parent : HD.Wire
  setup : Setup
  coins : List Raw

def openings (cc : Block 64) (setup : PublicSetup) (k : Nat) : ProbComp (Option Opening) := do
  let x ← $ᵗ Wide
  match masterBytes cc x with
  | none => return none
  | some parent =>
    let w ← setup (packedParent (num parent.1),parent.2)
    let xs ← tape drawRaw k
    return some ⟨x,parent,w,xs⟩

/-- Every live parent comes from the same programmed table that
    answers subsequent probes. The setup learns only its xpub. -/
theorem opening_trace (seed : Bytes) (length : 32 ≤ seed.size ∧ seed.size ≤ 64)
    (cc : Block 64) (setup : PublicSetup) (k : Nat) (o : Opening)
    (mem : some o ∈ support (openings cc setup k)) :
    let s := o.setup.table
    let sp := program s (masterAddr s seed) (masterStream s seed cc o.x)
    Triple.masterTrace sp seed (some o.parent) ∧
      derive sp 130 "hd/master" [seed] = be 66 o.x.val ++ cc.val := by
  unfold openings at mem
  obtain ⟨x,_,hx⟩ := mem_support_bind_peel _ _ mem
  cases result : masterBytes cc x with
  | none => simp [result] at hx
  | some parent =>
    rw [result] at hx
    obtain ⟨w,_,hw⟩ := mem_support_bind_peel _ _ hx
    obtain ⟨xs,_,he⟩ := mem_support_bind_peel _ _ hw
    simp only [support_pure,Set.mem_singleton_iff,Option.some.injEq] at he
    subst o
    have h := programmed_master w.table seed cc length x
    rw [result] at h
    exact h

def Opening.replay (o : Opening) (s : Profile) : Bool × List Bytes :=
  play (wireFresh o.parent o.setup.tail) s [] (fun _ => none) o.coins o.setup.strategy

def reference : Option Opening → Bool × List Bytes
  | none => (false,[])
  | some o => o.replay o.setup.table

def shared (seed : Bytes) (cc : Block 64) : Option Opening → Bool
  | none => false
  | some o =>
    let s := o.setup.table
    (o.replay (program s (masterAddr s seed) (masterStream s seed cc o.x))).1

theorem reference_eq (cc : Block 64) (setup : PublicSetup) (k : Nat) :
    (fun o => (reference o).1) <$> openings cc setup k =
      (($ᵗ Wide) >>= fun x => wireExperiment setup k (masterBytes cc x)) := by
  simp only [openings,map_eq_bind_pure_comp,bind_assoc,Function.comp_def]
  apply bind_congr
  intro x
  cases masterBytes cc x <;> simp only [wireExperiment,bind_assoc,pure_bind,reference,Opening.replay]

-- Filter only for the seed-guessing argument. The sibling game still
-- checks every logged address before it programs a new child.
def guesses (s : Profile) (log : List Bytes) : List Bytes := by
  classical
  exact log.filter fun m => decide (∃ seed, m = masterAddr s seed)

theorem guesses_cons (s : Profile) (log : List Bytes) (m : Bytes)
    (miss : ∀ seed, m ≠ masterAddr s seed) :
    guesses s (m :: log) = guesses s log := by
  classical
  simp [guesses,miss]

def guessCount : Option Opening → Nat
  | none => 0
  | some o => (guesses o.setup.table (reference (some o)).2).length

private theorem changed (w : Nat) (cc : Block 64) (o : Option Opening) :
    Pr{let z ← $ᵗ SeedDraw w}[shared (be w z.val) cc o ≠ (reference o).1] ≤
      (guessCount o : ℝ≥0∞) / (256^w : Nat) := by
  classical
  cases o with
  | none => simp [shared,reference]
  | some o =>
    refine le_trans ?_ (guess_bound o.setup.table w (guesses o.setup.table (reference (some o)).2))
    apply prEvent_mono
    intro z diff
    by_contra miss
    have h := until_probe o.parent o.setup.tail (be w z.val)
      (masterStream o.setup.table (be w z.val) cc o.x) o.setup.strategy
      o.setup.table [] (fun _ => none) o.coins (by
        intro hit
        apply miss
        exact List.mem_filter.mpr ⟨hit,decide_eq_true (Exists.intro (be w z.val) rfl)⟩)
    exact diff (congrArg Prod.fst h.2)

def coupledMaster (w : Nat) (cc : Block 64) (setup : PublicSetup) (k : Nat) :
    ProbComp (Bool × Bool) := do
  let o ← openings cc setup k
  let z ← $ᵗ SeedDraw w
  return (shared (be w z.val) cc o,(reference o).1)

def ProbeBudget (cc : Block 64) (setup : PublicSetup) (k q : Nat) : Prop :=
  ∀ o ∈ support (openings cc setup k), (reference o).2.length ≤ q

def GuessBudget (cc : Block 64) (setup : PublicSetup) (k q : Nat) : Prop :=
  ∀ o ∈ support (openings cc setup k), guessCount o ≤ q

theorem ProbeBudget.guesses_le {cc : Block 64} {setup : PublicSetup} {k q : Nat}
    (h : ProbeBudget cc setup k q) : GuessBudget cc setup k q := by
  intro o ho
  refine le_trans ?_ (h o ho)
  cases o with
  | none => exact Nat.zero_le _
  | some o => exact List.length_filter_le _ _

private theorem change_of_guesses (w : Nat) (cc : Block 64) (setup : PublicSetup) (k q : Nat)
    (budget : GuessBudget cc setup k q) :
    Pr{let b ← coupledMaster w cc setup k}[b.1 ≠ b.2] ≤ (q : ℝ≥0∞) / (256^w : Nat) := by
  unfold coupledMaster
  apply prEvent_bind_le_of_forall_le_of_support
  intro o ho
  simp only [prEvent_norm]
  refine (changed w cc o).trans ?_
  have := budget o ho
  gcongr

theorem master_change (w : Nat) (cc : Block 64) (setup : PublicSetup) (k q : Nat)
    (budget : ProbeBudget cc setup k q) :
    Pr{let b ← coupledMaster w cc setup k}[b.1 ≠ b.2] ≤ (q : ℝ≥0∞) / (256^w : Nat) :=
  change_of_guesses w cc setup k q budget.guesses_le

private theorem gap_of_guesses (w : Nat) (cc : Block 64) (setup : PublicSetup) (k q : Nat)
    (budget : GuessBudget cc setup k q) :
    ENNReal.absDiff Pr{let b ← coupledMaster w cc setup k}[b.1 = true]
      Pr{let b ← ($ᵗ Wide) >>= fun x => wireExperiment setup k (masterBytes cc x)}[b = true] ≤
        (q : ℝ≥0∞) / (256^w : Nat) := by
  have eq : Pr{let b ← coupledMaster w cc setup k}[b.2 = true] =
      Pr{let b ← ($ᵗ Wide) >>= fun x => wireExperiment setup k (masterBytes cc x)}[b = true] := by
    rw [← reference_eq]
    have fixed := prEvent_bind_congr_of_forall (openings cc setup k)
      (fun _ => $ᵗ SeedDraw w) (fun _ => pure ())
      (fun o _ => (reference o).1 = true) (fun o _ => (reference o).1 = true)
      (fun o => by
        simp only [map_eq_bind_pure_comp,Function.comp_def,OracleComp.prEvent_bind_const])
    simpa only [coupledMaster,prEvent_norm] using fixed
  have bound := change_of_guesses w cc setup k q budget
  rw [← eq,ENNReal.absDiff_le_iff]
  constructor
  · refine le_trans ?_ (add_le_add le_rfl bound)
    apply prEvent_le_prEvent_add_prEvent_of_imp
    intro b hb same
    exact (Classical.not_not.mp same).symm.trans hb
  · refine le_trans ?_ (add_le_add le_rfl bound)
    apply prEvent_le_prEvent_add_prEvent_of_imp
    intro b hb same
    exact (Classical.not_not.mp same).trans hb

theorem master_gap_shared (w : Nat) (cc : Block 64) (setup : PublicSetup) (k q : Nat)
    (budget : ProbeBudget cc setup k q) :
    ENNReal.absDiff Pr{let b ← coupledMaster w cc setup k}[b.1 = true]
      Pr{let b ← ($ᵗ Wide) >>= fun x => wireExperiment setup k (masterBytes cc x)}[b = true] ≤
        (q : ℝ≥0∞) / (256^w : Nat) :=
  gap_of_guesses w cc setup k q budget.guesses_le

local instance : SampleableType Scalar := SampleableType.ofFintype _

/-- The seed is uniform and independent of the fresh master prefix,
    fixed chain code and public setup. Only possible master queries count here. -/
theorem shared_of_guesses (w : Nat) (length : 32 ≤ w ∧ w ≤ 64)
    (cc : Block 64) (setup : PublicSetup) (k q : Nat)
    (budget : GuessBudget cc setup k q) :
    let sim := parents >>= fun d => simulate (packedParent d.val,cc.val) setup k
    ENNReal.absDiff Pr{let b ← coupledMaster w cc setup k}[b.1 = true]
      Pr{let b ← sim}[b.1 = true] ≤
      (q : ℝ≥0∞) / (256^w : Nat) +
      ((Security.drawEpsilon + 1 / (n : ℝ≥0∞)) + ((k : ℝ≥0∞) * prefixLoss +
        Pr{let ok ← dlogExperiment generator (solver cc.val setup k)}[ok = true])) := by
  intro sim
  -- The independent game does not read the seed. Any valid seed
  -- witnesses its wire theorem. The coupled game samples all seeds.
  have valid : 32 ≤ (be w 0).size ∧ (be w 0).size ≤ 64 := by simpa [be] using length
  exact (ENNReal.absDiff_triangle _ _ _).trans (add_le_add
    (gap_of_guesses w cc setup k q budget)
    (wire_hardened (be w 0) cc valid (masterBytes cc)
      (master_runs shake _ cc valid) setup k))

theorem shared_hardened (w : Nat) (length : 32 ≤ w ∧ w ≤ 64)
    (cc : Block 64) (setup : PublicSetup) (k q : Nat)
    (budget : ProbeBudget cc setup k q) :
    let sim := parents >>= fun d => simulate (packedParent d.val,cc.val) setup k
    ENNReal.absDiff Pr{let b ← coupledMaster w cc setup k}[b.1 = true]
      Pr{let b ← sim}[b.1 = true] ≤
      (q : ℝ≥0∞) / (256^w : Nat) +
      ((Security.drawEpsilon + 1 / (n : ℝ≥0∞)) + ((k : ℝ≥0∞) * prefixLoss +
        Pr{let ok ← dlogExperiment generator (solver cc.val setup k)}[ok = true])) :=
  shared_of_guesses w length cc setup k q budget.guesses_le

end
end P521.Spec.HDOracle.Multi
