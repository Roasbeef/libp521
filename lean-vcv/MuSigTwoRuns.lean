import MuSigChecked

/-!
Run two adaptive peers against the same public key and nonce pairs.
Each execution starts with all handles available. The simulator keeps
its equations across the reset. A successful replay at the same binding
must have the same weighted challenge.

The two profiles and peers are inputs. No claim about the distribution
of a pair of random-oracle forks follows from this simulation alone.
-/
namespace P521.Spec.Security.MuSig.OMDL.TwoRuns

open SchnorrCurve OracleComp OracleSpec Checked
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {q : Nat}

abbrev Rows (q : Nat) := Fin q → Option Coeff

/-- Record the public coefficients on the path selected by real answers.
    Failed attempts consume the handle without installing an equation. -/
def record (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p : Requests q) : Finset (Fin q) → Rows q → Rows q :=
  OracleComp.construct (spec := (Fin q × SigningRequest) →ₒ Option Bytes)
    (C := fun _ => Finset (Fin q) → Rows q → Rows q) (fun _ _ rows => rows)
    (fun r _ next live rows =>
      if r.1 ∈ live then
        let row := r.2.coefficients sp (x • generator) (publish (uv r.1))
        next (answer sp x (uv r.1) r.2) (live.erase r.1) (Function.update rows r.1 row)
      else next none live rows) p

private theorem frozen (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p : Requests q) (live : Finset (Fin q)) (rows : Rows q) (i : Fin q) (out : i ∉ live) :
    record sp x uv p live rows i = rows i := by
  induction p using OracleComp.inductionOn generalizing live rows with
  | pure d => rfl
  | query_bind r k ih =>
    simp only [record,construct_query_bind]
    split
    · rename_i present
      exact (ih _ _ _ (fun h => out (Finset.mem_erase.mp h).2)).trans
        (Function.update_of_ne (show i ≠ r.1 from fun h => out (h ▸ present)) _ _)
    · exact ih _ _ _ out

def Compatible (old rows : Rows q) : Prop :=
  ∀ i a b, old i = some a → rows i = some b → b.b = a.b → b.ea = a.ea

theorem conflict_iff (old rows : Rows q) :
    ¬ Compatible old rows ↔
      ∃ i a b, old i = some a ∧ rows i = some b ∧ b.b = a.b ∧ b.ea ≠ a.ea := by
  simp [Compatible,not_forall]

private def combine (x : Scalar) (uv : Scalar × Scalar) :
    Option Coeff → Option Coeff → Slot
  | none,none => .unused
  | some a,none | none,some a => .once a (a.share x uv)
  | some a,some b =>
    if ne : b.b ≠ a.b then .twice a (a.share x uv) b (b.share x uv) ne
    else .once a (a.share x uv)

private def table (x : Scalar) (uv : Fin q → Scalar × Scalar) (old rows : Rows q) : Table q :=
  fun i => combine x (uv i) (old i) (rows i)

private theorem update_table (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (old rows : Rows q) (i : Fin q) (r : Option Coeff) :
    table x uv old (Function.update rows i r) =
      Function.update (table x uv old rows) i (combine x (uv i) (old i) r) := by
  funext j
  by_cases h : j = i
  · subst j; simp [table]
  simp [table,h]

private theorem step (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (old rows : Rows q) (i : Fin q) (s : SigningRequest) (fresh : rows i = none)
    (next : Option Bytes → Player q) (k : Scalar → Player q)
    (ok : ∀ a b, old i = some a →
      s.coefficients sp (x • generator) (publish (uv i)) = some b → b.b = a.b → b.ea = a.ea) :
    let updated := Function.update rows i (s.coefficients sp (x • generator) (publish (uv i)))
    sign x uv (s.playerShare sp (x • generator) (publish ∘ uv) i next >>= k)
      (table x uv old rows) =
    sign x uv (next (answer sp x (uv i) s) >>= k) (table x uv old updated) := by
  rw [answer_eq sp x uv i]
  unfold SigningRequest.playerShare
  simp only [Function.comp_apply]
  cases h : s.coefficients sp (x • generator) (publish (uv i)) with
  | none =>
    rw [← fresh,Function.update_eq_self]
    rw [fresh]
    rfl
  | some b =>
    have hi : table x uv old rows i = combine x (uv i) (old i) none := by
      simp [table,fresh]
    simp only [bind_assoc,sign,play,construct_query_bind,hi,update_table]
    cases ho : old i with
    | none => rfl
    | some a =>
      by_cases eq : b.b = a.b
      · have same : b = a := by
          have weight := ok a b ho h eq
          exact congrArg₂ Coeff.mk eq weight
        subst b
        have keep : Function.update (table x uv old rows) i (.once a (a.share x (uv i))) =
            table x uv old rows := by
          rw [ho,combine] at hi
          rw [← hi,Function.update_eq_self]
        simp [Slot.plan,combine,keep]
      · simp [Slot.plan,combine,eq]

private theorem compile_bind (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p : Requests q) (live : Finset (Fin q)) (old rows : Rows q)
    (fresh : ∀ i ∈ live, rows i = none)
    (ok : Compatible old (record sp x uv p live rows)) (k : Scalar → Player q) :
    sign x uv (compile sp (x • generator) (publish ∘ uv) p live >>= k) (table x uv old rows) =
      sign x uv (k (real sp x uv p live)) (table x uv old (record sp x uv p live rows)) := by
  induction p using OracleComp.inductionOn generalizing live rows with
  | pure d => simp [compile,real,record]
  | query_bind r next ih =>
    simp only [record,compile,real,construct_query_bind] at ok ⊢
    by_cases present : r.1 ∈ live
    · simp only [present,ite_true] at ok ⊢
      refine (step sp x uv old rows r.1 r.2 (fresh _ present)
        (fun z => compile sp (x • generator) (publish ∘ uv) (next z) (live.erase r.1))
        k ?_).trans (ih _ _ _ ?_ ok)
      · intro a b ha hb
        apply ok r.1 a b ha
        refine (frozen sp x uv (next _) (live.erase r.1) _ r.1 (Finset.notMem_erase _ _)).trans ?_
        rw [Function.update_self,hb]
      · intro j hj
        obtain ⟨ne,h⟩ := Finset.mem_erase.mp hj
        rw [Function.update_of_ne ne,fresh _ h]
    · simp only [present,ite_false] at ok ⊢
      exact ih none _ _ fresh ok

/-- The second program may depend on the first output. Both peers can
    capture the public inputs and their random tapes in these functions. -/
structure Pair (q : Nat) where
  first : Requests q
  second : Scalar → Requests q
  join : Scalar → Scalar → Scalar

/-- Only successful equations on the actual two secret-key paths can
    conflict. The first output determines which second path to inspect. -/
def Pair.clean (p : Pair q) (sp tp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar) : Prop :=
  let d := real sp x uv p.first Finset.univ
  Compatible (record sp x uv p.first Finset.univ (fun _ => none))
    (record tp x uv (p.second d) Finset.univ (fun _ => none))

def Pair.output (p : Pair q) (sp tp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar) :
    Scalar :=
  let d := real sp x uv p.first Finset.univ
  p.join d (real tp x uv (p.second d) Finset.univ)

def Pair.player (p : Pair q) (sp tp : Profile) (X : Point) (pairs : Fin q → Point × Point) :
    Player q := do
  let d ← compile sp X pairs p.first Finset.univ
  let e ← compile tp X pairs (p.second d) Finset.univ
  return p.join d e

theorem exact_runs (sp tp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p : Pair q) (ok : p.clean sp tp x uv) :
    sign x uv (p.player sp tp (x • generator) (publish ∘ uv)) (fun _ => .unused) =
      p.output sp tp x uv := by
  let blank : Rows q := fun _ => none
  let rows := record sp x uv p.first Finset.univ blank
  have first : Compatible blank rows := by intro i a b h; contradiction
  have reset : table x uv blank rows = table x uv rows blank := by
    funext i
    simp only [table,blank]
    cases rows i <;> rfl
  unfold Pair.player
  rw [show (fun _ : Fin q => Slot.unused) = table x uv blank blank from rfl,
    compile_bind sp x uv p.first _ blank blank (fun _ _ => rfl) first, reset,
    compile_bind tp x uv _ _ rows blank (fun _ _ => rfl) ok]
  rfl

abbrev PeerPair (q : Nat) := Point → (Fin q → Point × Point) → Pair q

def translate (sp tp : Profile) (a : PeerPair q) : Adversary q :=
  fun X pairs => (a X pairs).player sp tp X pairs

/-- Resetting the claim policy does not give the solver a second budget. -/
theorem cost (sp tp : Profile) (a : PeerPair q) (X : Point) (pairs : Fin q → Point × Point) :
    (solver (translate sp tp a) X pairs).IsQueryBoundP (fun _ => True) (2*q) :=
  solver_cost _ _ _

theorem solve_iff (sp tp : Profile) (a : PeerPair q) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (ok : (a (x • generator) (publish ∘ uv)).clean sp tp x uv) :
    (simulateQ (logs (x • generator) (publish ∘ uv))
      (solver (translate sp tp a) (x • generator) (publish ∘ uv))).run = (x,List.ofFn uv) ↔
      (a (x • generator) (publish ∘ uv)).output sp tp x uv = x := by
  have eq := solve_correct x uv (translate sp tp a (x • generator) (publish ∘ uv))
    (fun _ => .unused) (fun _ => trivial)
  unfold translate at eq
  rw [exact_runs _ _ _ _ _ ok] at eq
  simpa only [solver,translate,List.finRange,List.map_ofFn,Function.comp_def] using eq

/-- Average over arbitrary challenge draws and public strategies. The
    error event is measured on real paths before the simulation. -/
theorem success_bound (sp tp : Profile) (draw : ProbComp (Scalar × (Fin q → Scalar × Scalar)))
    (coins : ProbComp (PeerPair q)) :
    let game := do
      let c ← draw
      let a ← coins
      pure (c.1,c.2,a)
    Pr{let (x,uv,a) ← game}[(a (x • generator) (publish ∘ uv)).output sp tp x uv = x] ≤
    Pr{let (x,uv,a) ← game}[
      (simulateQ (logs (x • generator) (publish ∘ uv))
        (solver (translate sp tp a) (x • generator) (publish ∘ uv))).run =
          (x,List.ofFn uv)] +
    Pr{let (x,uv,a) ← game}[¬ (a (x • generator) (publish ∘ uv)).clean sp tp x uv] := by
  intro game
  refine le_trans ?_ (prEvent_or_le game _ _)
  apply prEvent_mono
  rintro ⟨x,uv,a⟩ hit
  exact or_iff_not_imp_right.mpr fun good => (solve_iff sp tp a x uv (not_not.mp good)).mpr hit

end
end P521.Spec.Security.MuSig.OMDL.TwoRuns
