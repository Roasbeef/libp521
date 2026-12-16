import Descendant
import MasterShared
import MasterWalk

/-!
The first edge below the master must be hardened. Once the game has
returned that private child, either kind of edge can follow. We can
compute these later steps with the same raw oracle as the adversary.
-/

namespace P521.Spec.HDOracle.Multi

open OracleComp SchnorrCurve DiffieHellman
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

/-- On Go's uint32 indices, a private path trace returns the same bytes
    as the logged walk, including rejection at an intermediate child. -/
theorem walkLog_trace (s : Profile) (p : Node) (path : List Nat) (log : List Bytes)
    (out : Option HD.Wire) (good : HD.valid p) (indices : ∀ i ∈ path, i < 2^32)
    (trace : HD.walk (HD.privateStep s) (HD.wire (be 66) p) path out) :
    out = (walkLog s (some p) path log).1.map (HD.wire (be 66)) := by
  rw [HD.private_path s p path out good indices trace, HD.walk_result s p path indices,
    walkLog_result]
  rfl

private theorem child_ne_master (s : Profile) (p : Node) (i : Nat) (seed : Bytes) :
    childAddress s.id p i ≠ masterAddr s seed := by
  unfold childAddress
  dsimp only
  split
  · exact other_label s seed "hd/hardened" _ (by decide) (by decide)
  · exact other_label s seed "hd/normal" _ (by decide) (by decide)

theorem walkLog_guesses (s : Profile) (parent : Option Node) (path : List Nat)
    (log : List Bytes) :
    guesses s (walkLog s parent path log).2 = guesses s log := by
  induction path generalizing parent log with
  | nil => cases parent <;> rfl
  | cons i tail ih =>
    cases parent with
    | none => rfl
    | some p =>
      rw [walkLog]
      split
      · rw [ih,guesses_cons _ _ _ (child_ne_master s p i)]
      · rfl

inductive Tree where
  | done (bit : Bool)
  | ask (msg : Bytes) (len : Nat) (next : Bytes → Tree)
  | derive (i : Index) (path : List Nat) (next : Option Node → Tree)

/-- An empty suffix exposes the first child. Longer suffixes expose
    just the last node, or none if any step failed. -/
def Tree.compile (id : String) : Tree → Strategy
  | .done bit => .done bit
  | .ask m len next => .ask m len fun b => compile id (next b)
  | .derive i path next => .reveal i fun parent =>
      descend id parent path fun out => compile id (next out)

/-- Charge every explicit probe, even if the caller repeats an address.
    The sibling tape independently limits distinct first indices. -/
def Tree.Fits (q : Nat) : Tree → Prop
  | .done _ => True
  | .ask _ _ next => 0 < q ∧ ∀ b, Fits (q-1) (next b)
  | .derive _ _ next => ∀ out, Fits q (next out)

/-- Charge explicit probes as before, but a derivation whose label
    excludes the master address needs no seed-guess budget. It still
    runs through the same byte oracle and appears in the solver log. -/
def Tree.SeedFits (id : String) (q : Nat) : Tree → Prop
  | .done _ => True
  | .ask m _ next =>
    (0 < q ∧ ∀ b, SeedFits id (q-1) (next b)) ∨
    ((∀ seed, m ≠ Security.query id 130 "hd/master" [seed]) ∧
      ∀ b, SeedFits id q (next b))
  | .derive _ _ next => ∀ out, SeedFits id q (next out)

theorem Tree.Fits.seedFits (id : String) (a : Tree) (q : Nat) (h : a.Fits q) :
    a.SeedFits id q := by
  induction a generalizing q with
  | done => trivial
  | ask _ _ _ ih => exact Or.inl ⟨h.1,fun b => ih b _ (h.2 b)⟩
  | derive _ _ _ ih => exact fun out => ih out _ (h out)

theorem Tree.seed_guess_bound (parent : HD.Wire) (tail : Index → Bytes) (a : Tree)
    (s : Profile) (log : List Bytes) (cache : Cache) (xs : List Raw)
    (q : Nat) (fits : a.SeedFits s.id q) :
    let run := play (wireFresh parent tail) s log cache xs (a.compile s.id)
    (guesses s run.2).length ≤ (guesses s log).length + q := by
  classical
  induction a generalizing s log cache xs q with
  | done bit => exact Nat.le_add_right _ _
  | ask m len next ih =>
    rw [SeedFits] at fits
    simp only [compile,play]
    rcases fits with fits | ⟨miss,free⟩
    case inr =>
      have h := ih (s.expand m len) s (m :: log) cache xs q (free _)
      rw [guesses_cons s log m miss] at h
      exact h
    refine (ih (s.expand m len) s (m :: log) cache xs (q-1) (fits.2 _)).trans ?_
    have pos := fits.1
    simp only [guesses,List.filter_cons]
    split
    · rw [List.length_cons]
      omega
    · omega
  | derive i path next ih =>
    rw [SeedFits] at fits
    have rest (t : Profile) (child : Option Node) (c : Cache) (ys : List Raw) (same : t.id = s.id) :
        (guesses t (play (wireFresh parent tail) t log c ys
          (descend t.id child path fun out => (next out).compile t.id)).2).length ≤
          (guesses t log).length + q := by
      rw [play_descend]
      refine (ih _ t _ c ys q (by rw [same]; exact fits _)).trans ?_
      rw [walkLog_guesses]
    cases hit : cache i with
    | some child =>
      cases xs <;> simp only [compile,play,hit] <;> exact rest s child _ _ rfl
    | none =>
      cases xs with
      | nil =>
        simp only [compile,play,hit]
        exact Nat.le_add_right _ _
      | cons x xs =>
        simp only [compile,play,hit]
        let step := wireFresh parent tail s log i x
        have same : step.1.id = s.id := by
          unfold step wireFresh
          dsimp only
          split <;> rfl
        have h := rest step.1 step.2 (Function.update cache i (some step.2)) xs same
        simp only [guesses,masterAddr,HDOracle.query,same] at h ⊢
        exact h

theorem Tree.guess_bound (parent : HD.Wire) (tail : Index → Bytes) (a : Tree)
    (s : Profile) (log : List Bytes) (cache : Cache) (xs : List Raw)
    (q : Nat) (fits : a.Fits q) :
    let run := play (wireFresh parent tail) s log cache xs (a.compile s.id)
    (guesses s run.2).length ≤ (guesses s log).length + q := by
  exact Tree.seed_guess_bound parent tail a s log cache xs q (fits.seedFits s.id a q)

structure TreeSetup where
  table : Profile
  strategy : Tree
  tail : Index → Bytes

def TreeSetup.lower (t : TreeSetup) : Setup :=
  ⟨t.table,t.strategy.compile t.table.id,t.tail⟩

abbrev PublicTree := (Bytes × Bytes) → ProbComp TreeSetup

def lowerTree (setup : PublicTree) : PublicSetup :=
  fun pub => TreeSetup.lower <$> setup pub

theorem seed_budget (cc : Block 64) (setup : PublicTree) (k q : Nat)
    (bound : ∀ pub, ∀ t ∈ support (setup pub), t.strategy.SeedFits t.table.id q) :
    GuessBudget cc (lowerTree setup) k q := by
  intro o ho
  unfold openings at ho
  obtain ⟨x,_,hx⟩ := mem_support_bind_peel _ _ ho
  cases result : masterBytes cc x with
  | none =>
    simp [result] at hx
    subst o
    exact Nat.zero_le _
  | some parent =>
    rw [result] at hx
    obtain ⟨w,hw,rest⟩ := mem_support_bind_peel _ _ hx
    obtain ⟨xs,_,he⟩ := mem_support_bind_peel _ _ rest
    simp only [support_pure,Set.mem_singleton_iff] at he
    subst o
    simp only [lowerTree,support_map,Set.mem_image] at hw
    obtain ⟨t,ht,rfl⟩ := hw
    have h := Tree.seed_guess_bound parent t.tail t.strategy t.table [] (fun _ => none)
      xs q (bound _ t ht)
    rw [show (guesses t.table []).length = 0 from rfl, zero_add] at h
    exact h

theorem tree_budget (cc : Block 64) (setup : PublicTree) (k q : Nat)
    (bound : ∀ pub, ∀ t ∈ support (setup pub), t.strategy.Fits q) :
    GuessBudget cc (lowerTree setup) k q := by
  exact seed_budget cc setup k q fun pub t ht => (bound pub t ht).seedFits _ _ _

local instance : SampleableType Scalar := SampleableType.ofFintype _

/-- The sibling budget charges distinct first edges. Descending from an
    exposed child costs no additional seed guesses. Descendant reads
    remain visible to the discrete-log solver. -/
theorem shared_tree (w : Nat) (length : 32 ≤ w ∧ w ≤ 64)
    (cc : Block 64) (setup : PublicTree) (k q : Nat)
    (bound : ∀ pub, ∀ t ∈ support (setup pub), t.strategy.Fits q) :
    let a := lowerTree setup
    let sim := parents >>= fun d => simulate (packedParent d.val,cc.val) a k
    ENNReal.absDiff Pr{let b ← coupledMaster w cc a k}[b.1 = true]
      Pr{let b ← sim}[b.1 = true] ≤
      (q : ℝ≥0∞) / (256^w : Nat) +
      ((Security.drawEpsilon + 1 / (n : ℝ≥0∞)) + ((k : ℝ≥0∞) * prefixLoss +
        Pr{let ok ← dlogExperiment generator (solver cc.val a k)}[ok = true])) :=
  shared_of_guesses w length cc (lowerTree setup) k q (tree_budget cc setup k q bound)

end
end P521.Spec.HDOracle.Multi
