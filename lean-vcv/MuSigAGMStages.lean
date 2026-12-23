import MuSigAGMChallenge
import MuSigAGMWeightMenu

/-!
There are two fresh draws in this experiment. Between them the peer
can read more bindings, then choose a nonce and a new table of rows.
It can read more bindings after seeing the challenge. Only the entries
already available at a cut need a consistent weighted challenge.
-/
namespace P521.Spec.Security.MuSig.AGM.Menu

open OracleComp OMDL OMDL.Binding SchnorrCurve WeightFork
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

variable {q k m l : Nat}

def Consistent (table : Fin m → Coeff) : Prop :=
  ∀ i j, (table i).b = (table j).b → (table i).ea = (table j).ea

def Available (table : Fin m → Coeff) (past t : Reads) (a : Coeff) : Prop :=
  (∃ j, a = table j) ∨
  ∃ addr u, (addr,u) ∈ t ∧ addr ∉ past.map Prod.fst ∧ a.b = reducedChallenge u

def Explained (f : Form q) (allowed : Coeff → Prop) : Prop :=
  ∃ a : Single.Rows q, (∀ i, f.first i ≠ 0 → allowed (a i)) ∧
    ∀ i, residual f a i = 0

/-- Only issued rows need an entry. This implication is pointwise, so
    the caller must still justify which entries the experiment supplies. -/
theorem rank_failure_explained {α : Type} (report : α → Form q × Scalar)
    (h : Single.Transcript q α) (allowed : Coeff → Prop)
    (covered : ∀ i, i ∉ h.2.2 → allowed (h.2.1 i))
    (loss : ¬ Single.Independent report h) : Explained (report h.1).1 allowed := by
  unfold Single.Independent at loss
  push Not at loss
  obtain ⟨unused,dep⟩ := (Single.dependent_released _ _ _).mp loss
  exact ⟨h.2.1,fun i nz => covered i (fun mem => nz (unused i mem).1),dep⟩

/-- With no new hit, every contributing coefficient has an earlier entry. -/
theorem earlier {f : Form q} {table : Fin m → Coeff} {past t : Reads}
    (clean : ¬ Late.newHit f past t) (dep : Explained f (Available table past t)) :
    Explained f (fun c => ∃ j, c = table j) := by
  obtain ⟨a,ok,zero⟩ := dep
  refine ⟨a,fun i nz => ?_,zero⟩
  rcases ok i nz with old | ⟨addr,u,mem,new,eq⟩
  · exact old
  exact (clean ⟨(addr,u),mem,fun h => new (List.mem_map.mpr ⟨_,h,rfl⟩),i,nz,
    (sub_eq_zero.mp (zero (some i))).trans (congrArg (f.first i * ·) eq)⟩).elim

theorem fill (j : Fin m) {f : Form q} {table : Fin m → Coeff}
    (dep : Explained f (fun c => ∃ u, c = table u)) : Dependent f table := by
  obtain ⟨a,ok,zero⟩ := dep
  have slots : ∀ i, ∃ u, f.first i ≠ 0 → a i = table u := by
    intro i
    by_cases nz : f.first i ≠ 0
    · obtain ⟨u,h⟩ := ok i nz
      exact ⟨u,fun _ => h⟩
    exact ⟨j,fun h => (nz h).elim⟩
  choose pick eq using slots
  refine ⟨pick,fun i => Eq.trans ?_ (zero i)⟩
  cases i with
  | none =>
    simp only [residual]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : f.first i = 0
    · simp [h]
    rw [eq i h]; rfl
  | some i =>
    by_cases h : f.first i = 0
    · simp [residual,h]
    simp only [residual,eq i h,Function.comp_apply]

structure Round (q l : Nat) where
  nonce : Form q
  tweak : Scalar
  table : Fin l → Coeff
  next : ChallengeDraw → Binding.Strategy

def after (keys : Fin k → Form q) (w : Weights k) (r : Round q l)
    (past : Reads) (post : Nat) : ProbComp Prop := do
  let u ← $ᵗ ChallengeDraw
  let t ← Binding.run (r.next u) post past
  return Explained (r.nonce.signature keys w r.tweak (shortScalar u))
    (Available r.table past t)

private theorem after_bound (keys : Fin k → Form q) (w : Weights k) (r : Round q l)
    (past : Reads) (post : Nat) (j : Fin l) (ok : Consistent r.table)
    (indep : ¬ Dependent (Form.weighted keys w) r.table) :
    Pr{let win ← after keys w r past post}[win = True] ≤
      ↑(q*l) * shortRate + shortRate + post * (q * rate) := by
  unfold after
  refine le_trans ?_ (add_le_add (challenge_menu_bound r.nonce keys w r.tweak r.table ok indep) le_rfl)
  refine prEvent_bind_le_prEvent_add_of_support (m := ProbComp) _ _ _ (fun x : Prop => x = True) ?_
  intro u _ safe
  let f := r.nonce.signature keys w r.tweak (shortScalar u)
  simp only [← map_eq_pure_bind,prEvent_map,eq_iff_iff,iff_true]
  refine le_trans ?_ (Late.newHit_bound f past (r.next u) post)
  apply prEvent_mono
  intro t dep
  by_contra clean
  exact safe (fill j (earlier clean dep))

open Classical in
/-- Count only tables whose old entries agree with the initial menu.
    Any other entry must use a binding first drawn in this interval. -/
def between (keys : Fin k → Form q) (w : Weights k) (table : Fin m → Coeff)
    (past : Reads) (next : Binding.Strategy) (choose : Reads → Round q l)
    (pre post : Nat) : ProbComp Prop := do
  let t ← Binding.run next pre past
  let r := choose t
  if Consistent r.table ∧ (∀ i, Available table past t (r.table i)) then
    after keys w r t post
  else return False

local instance (k : Nat) : SampleableType (Fin k → ChallengeDraw) :=
  SampleableType.ofFintype _

def rawWeights (k : Nat) : ProbComp (Fin k → ChallengeDraw) :=
  $ᵗ (Fin k → ChallengeDraw)

def weightsOf (u : Fin k → ChallengeDraw) : Weights k :=
  fun i => reducedChallenge (u i)

open Live.RawChallenge Live.RawChallenge.Reservations in
/-- Read the actual weight and challenge addresses. Equality of the
    bytes suffices here. Independence and freshness are separate goals. -/
theorem raw_report (sp : Profile) (pk : Bytes) (a : Single.Strategy q)
    (log : Log) (agg : PackedPoint)
    (u : Fin (a.submit pk log).out.ctx.keys.length → ChallengeDraw) (v : ChallengeDraw)
    (valid : eligible sp pk log (a.submit pk log).out = some agg)
    (weight : ∀ i, sp.expand (weightAddress sp (a.submit pk log).out.ctx.keys i) 66 =
      (wideBytes (u i)).val)
    (chall : sp.expand (address sp.id
      ((a.submit pk log).out.message,agg,(a.submit pk log).out.nonce)) 32 =
      be 32 (SchnorrRoute.first32 v).val) :
    let sub := a.submit pk log
    (Single.report sp pk a log).1 =
      sub.nonce.signature (Function.update sub.keys sub.slot Form.honest)
        (weightsOf u) (tweakOffset sub.out.ctx.tweaks) (shortScalar v) := by
  have weights : Form.weights sp (a.submit pk log).out.ctx.keys = weightsOf u := by
    funext i
    exact congrArg (fun bytes => ((num bytes % 2^521 % n : Nat) : Scalar)) (weight i)
  have ch : challenge sp agg.val (a.submit pk log).out.message (a.submit pk log).out.nonce.val =
      shortScalar v := by
    refine (congrArg (fun bytes => ((num bytes % 2^256 : Nat) : Scalar)) chall).trans ?_
    rw [Triple.num_be _ _ (SchnorrRoute.first32 v).isLt,
      Nat.mod_eq_of_lt (SchnorrRoute.first32 v).isLt]
    rfl
  simp only [Single.report,valid,Option.map_some,Option.getD_some,weights,ch]

/-- The roster representations precede the weights. The second menu,
    nonce representation and tweak may depend on all intervening reads
    and on the complete weight replies, including their unreduced bytes. -/
private theorem staged_bound_of_initial (keys : Fin k → Form q)
    (table : Fin m → Coeff) (slot : Fin l)
    (past : Reads) (next : (Fin k → ChallengeDraw) → Binding.Strategy)
    (choose : (Fin k → ChallengeDraw) → Reads → Round q l) (pre post : Nat)
    (ρ : ℝ≥0∞)
    (initial : Pr{let w ← reducedDraw k}[Explained (Form.weighted keys w)
      (fun c => ∃ u, c = table u)] ≤ ρ) :
    Pr{let win ← rawWeights k >>= fun u =>
        between keys (weightsOf u) table past (next u) (choose u) pre post}[win = True] ≤
      ρ +
        (pre * (q * rate) + (↑(q*l) * shortRate + shortRate + post * (q * rate))) := by
  rw [reducedDraw,prEvent_map] at initial
  refine le_trans ?_ (add_le_add initial le_rfl)
  refine prEvent_bind_le_prEvent_add_of_support (m := ProbComp) _ _ _ (fun x : Prop => x = True) ?_
  intro u _ indep
  let w := weightsOf u
  unfold between
  refine le_trans ?_ (add_le_add (Late.newHit_bound (Form.weighted keys w) past (next u) pre) le_rfl)
  refine prEvent_bind_le_prEvent_add_of_support (m := ProbComp) _ _ _ (fun x : Prop => x = True) ?_
  intro t _ clean
  dsimp only
  split
  · rename_i valid
    apply after_bound keys w (choose u t) t post slot valid.1
    rintro ⟨pick,zero⟩
    exact indep (earlier clean (table := table) ⟨_,fun i _ => valid.2 (pick i),zero⟩)
  simp

/-- The roster term uses the point mass of one reduced weight.
    Subsequent stages can still inspect the entire raw table. -/
theorem reduced_staged_bound (keys : Fin k → Form q) (j : Fin k) (honest : keys j = Form.honest)
    (table : Fin m → Coeff) (ok : Consistent table) (slot : Fin l)
    (past : Reads) (next : (Fin k → ChallengeDraw) → Binding.Strategy)
    (choose : (Fin k → ChallengeDraw) → Reads → Round q l) (pre post : Nat) :
    Pr{let win ← rawWeights k >>= fun u =>
        between keys (weightsOf u) table past (next u) (choose u) pre post}[win = True] ≤
      (↑(q*m) + 1) * rate +
        (pre * (q * rate) + (↑(q*l) * shortRate + shortRate + post * (q * rate))) := by
  exact staged_bound_of_initial keys table slot past next choose pre post _
    (reduced_weight_menu_bound keys j honest table ok)

theorem staged_bound (keys : Fin k → Form q) (j : Fin k) (honest : keys j = Form.honest)
    (table : Fin m → Coeff) (ok : Consistent table) (slot : Fin l)
    (past : Reads) (next : (Fin k → ChallengeDraw) → Binding.Strategy)
    (choose : (Fin k → ChallengeDraw) → Reads → Round q l) (pre post : Nat) :
    Pr{let win ← rawWeights k >>= fun u =>
        between keys (weightsOf u) table past (next u) (choose u) pre post}[win = True] ≤
      ((↑(q*m) + 1) * (n : ℝ≥0∞)⁻¹ + ↑k * drawEpsilon) +
        (pre * (q * rate) + (↑(q*l) * shortRate + shortRate + post * (q * rate))) := by
  exact staged_bound_of_initial keys table slot past next choose pre post _
    (weight_menu_bound keys j honest table ok)

end
end P521.Spec.Security.MuSig.AGM.Menu
