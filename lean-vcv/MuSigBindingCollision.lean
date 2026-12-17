import MuSigTwoRuns
import MuSigOMDLReplay

/-!
A probe can choose an address after inspecting earlier answers. Charge
only the first read at each address. We retain the entire 66-byte draw,
so later queries can inspect the same bytes before choosing a row.
-/
namespace P521.Spec.Security.MuSig.OMDL.Binding

open OracleComp OracleSpec SchnorrCurve TwoRuns
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

abbrev Reads := List (Bytes × ChallengeDraw)
abbrev Strategy := Nat → Reads → ProbComp Bytes

def Unique (t : Reads) : Prop :=
  ∀ a u b v, (a,u) ∈ t → (b,v) ∈ t → reducedChallenge u = reducedChallenge v → a = b

def run (next : Strategy) : Nat → Reads → ProbComp Reads
  | 0, t => pure t
  | k+1, t => do
    let addr ← next k t
    if addr ∈ t.map Prod.fst then run next k t
    else do
      let u ← $ᵗ ChallengeDraw
      run next k ((addr,u) :: t)

def rate : ℝ≥0∞ := 129 / (256^66 : Nat)

private theorem hit (t : Reads) :
    Pr{let u ← $ᵗ ChallengeDraw}[reducedChallenge u ∈ t.map (reducedChallenge ∘ Prod.snd)] ≤
      t.length * rate := by
  induction t with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons,List.mem_cons,Function.comp_apply,List.length_cons,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm]
    exact (prEvent_or_le _ _ _).trans (add_le_add (Replay.reduced_hit _) ih)

private theorem extend {t : Reads} (ok : Unique t) (addr : Bytes) (u : ChallengeDraw)
    (fresh : reducedChallenge u ∉ t.map (reducedChallenge ∘ Prod.snd)) :
    Unique ((addr,u) :: t) := by
  intro a x b y hx hy eq
  rcases List.mem_cons.mp hx with e | oldX
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rcases List.mem_cons.mp hy with e | hy
    · exact (Prod.mk.inj e).1.symm
    exact (fresh (List.mem_map.mpr ⟨_,hy,eq.symm⟩)).elim
  rcases List.mem_cons.mp hy with e | hy
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (fresh (List.mem_map.mpr ⟨(a,x),oldX,eq⟩)).elim
  exact ok _ _ _ _ oldX hy eq

private theorem bound (next : Strategy) (k size : Nat) (t : Reads) (ok : Unique t)
    (len : t.length ≤ size) :
    Pr{let final ← run next k t}[¬ Unique final] ≤
      ((size+k).choose 2 - size.choose 2 : Nat) * rate := by
  induction k generalizing t size with
  | zero => simp [run,ok]
  | succ k ih =>
    rw [run]
    have split : (size+(k+1)).choose 2 - size.choose 2 =
        size + ((size+1+k).choose 2 - (size+1).choose 2) := by
      have h := Nat.choose_le_choose 2 (show size+1 ≤ size+1+k by omega)
      rw [Nat.choose_succ_succ size 1, Nat.choose_one_right] at h ⊢
      rw [show size+(k+1) = size+1+k by omega]
      change size + size.choose 2 ≤ (size+1+k).choose 2 at h
      change _ = size + ((size+1+k).choose 2 - (size + size.choose 2))
      omega
    rw [split,Nat.cast_add,add_mul]
    refine prEvent_bind_le_of_forall_le _ _ _ fun addr => ?_
    split
    · exact (ih (size+1) t ok (by omega)).trans le_add_self
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun u => reducedChallenge u ∈ t.map (reducedChallenge ∘ Prod.snd)) _
      (ε := (((size+1+k).choose 2 - (size+1).choose 2 : Nat) : ℝ≥0∞) * rate)
      fun u _ fresh => ih (size+1) _ (extend ok addr u fresh) (by simp [len])).trans ?_
    exact add_le_add ((hit t).trans (mul_le_mul' (Nat.cast_le.mpr len) le_rfl)) le_rfl

/-- The schedule sees the previous draws, including those obtained
    before either signing request. Repeated addresses keep their draw. -/
theorem collision_bound (next : Strategy) (k : Nat) :
    Pr{let t ← run next k []}[¬ Unique t] ≤ k.choose 2 * rate := by
  simpa using bound next k 0 [] (by simp [Unique]) le_rfl

variable {q : Nat}

/-- Identify the address used for each successful signing equation.
    A caller must establish this property for the histories it supplies. -/
def Recorded (t : Reads) (rows : Rows q) (addr : Fin q → Bytes) : Prop :=
  ∀ i a, rows i = some a → ∃ u, (addr i,u) ∈ t ∧ reducedChallenge u = a.b

def SameAddress (old rows : Rows q) (l r : Fin q → Bytes) : Prop :=
  ∃ i a b, old i = some a ∧ rows i = some b ∧ l i = r i ∧ a.ea ≠ b.ea

/-- Equal bindings at one address are expected. A change in the
    weighted challenge there still needs a separate argument. -/
theorem conflict (t : Reads) (old rows : Rows q) (l r : Fin q → Bytes)
    (first : Recorded t old l) (second : Recorded t rows r)
    (bad : ¬ Compatible old rows) : ¬ Unique t ∨ SameAddress old rows l r := by
  obtain ⟨i,a,b,ha,hb,eq,ne⟩ := (conflict_iff old rows).mp bad
  obtain ⟨u,hu,eu⟩ := first i a ha
  obtain ⟨v,hv,ev⟩ := second i b hb
  exact or_iff_not_imp_left.mpr fun good =>
    ⟨i,a,b,ha,hb,not_not.mp good _ _ _ _ hu hv (eu.trans (eq.symm.trans ev.symm)),ne.symm⟩

theorem conflict_bound (next : Strategy) (k : Nat)
    (old rows : Reads → Rows q) (l r : Reads → Fin q → Bytes)
    (first : ∀ t ∈ support (run next k []), Recorded t (old t) (l t))
    (second : ∀ t ∈ support (run next k []), Recorded t (rows t) (r t)) :
    Pr{let t ← run next k []}[¬ Compatible (old t) (rows t)] ≤
      k.choose 2 * rate +
      Pr{let t ← run next k []}[SameAddress (old t) (rows t) (l t) (r t)] := by
  refine le_trans ?_ (add_le_add (collision_bound next k) le_rfl)
  refine le_trans ?_ (prEvent_or_le _ _ _)
  exact prEvent_mono_of_support _ _ _ fun t ht =>
    conflict t _ _ _ _ (first t ht) (second t ht)

end
end P521.Spec.Security.MuSig.OMDL.Binding
