import MuSigTwoRuns

/-!
The two weight settings share a public key. Each has a separate pool
of nonce pairs, and its two challenge histories use the same pool.
Both pools live in one discrete log experiment. In particular, the
second simulation cannot spend the first pool's query budget again.
-/
namespace P521.Spec.Security.MuSig.OMDL.Pools

open OracleComp OracleSpec SchnorrCurve TwoRuns
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {q r : Nat}

/-- Route every request to its own part of the challenge table. -/
def route (f : Fin q → Fin r) (p : Player q) : Player r :=
  OracleComp.construct (spec := (Fin q × Coeff) →ₒ Option Scalar)
    (C := fun _ => Player r) pure (fun req _ next =>
      OracleSpec.query (spec := (Fin r × Coeff) →ₒ Option Scalar)
        (f req.1,req.2) >>= next) p

/-- The continuation may inspect any slot outside the selected pool.
    The proof keeps the original table there, including earlier equations. -/
private theorem routed (x : Scalar) (uv : Fin r → Scalar × Scalar)
    (f : Fin q → Fin r) (inj : Function.Injective f) (p : Player q)
    (t : Table r) (k : Scalar → Player r) :
    ∃ u : Table r, (∀ j, (∀ i, f i ≠ j) → u j = t j) ∧
      sign x uv (route f p >>= k) t =
        sign x uv (k (sign x (uv ∘ f) p (t ∘ f))) u := by
  induction p using OracleComp.inductionOn generalizing t with
  | pure d => exact ⟨t,fun _ _ => rfl,by simp [route,sign,play]; rfl⟩
  | query_bind req next ih =>
    simp only [route,construct_query_bind,bind_assoc,sign,play,Function.comp_apply]
    cases h : (t (f req.1)).plan req.2 with
    | reply z => exact ih z t
    | read save =>
      let z := req.2.share x (uv (f req.1))
      let u := Function.update t (f req.1) (save z)
      obtain ⟨v,frame,same⟩ := ih (some z) u
      have restrict : u ∘ f = Function.update (t ∘ f) req.1 (save z) := by
        funext i
        by_cases eq : i = req.1
        · subst i; simp [u]
        simp [u,eq,inj.ne eq]
      refine ⟨v,fun j outside => (frame j outside).trans
        (Function.update_of_ne (outside req.1).symm _ _),?_⟩
      rw [restrict] at same
      exact same

def left (q : Nat) : Fin q → Fin (q+q) := Fin.castAdd q
def right (q : Nat) : Fin q → Fin (q+q) := Fin.natAdd q

theorem separate (x : Scalar) (uv : Fin (q+q) → Scalar × Scalar)
    (a b : Player q) (join : Scalar → Scalar → Scalar) :
    sign x uv (do
      let d ← route (left q) a
      let e ← route (right q) b
      return join d e) (fun _ => .unused) =
    join (sign x (uv ∘ left q) a (fun _ => .unused))
      (sign x (uv ∘ right q) b (fun _ => .unused)) := by
  have l : Function.Injective (left q) := by
    intro i j h
    exact Fin.ext (congrArg (@Fin.val (q+q)) h)
  have r : Function.Injective (right q) := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  obtain ⟨t,frame,eq⟩ := routed x uv (left q) l a (fun _ => .unused)
    (fun d => route (right q) b >>= fun e => pure (join d e))
  have fresh : t ∘ right q = fun _ => .unused := by
    funext j
    apply frame
    intro i h
    have eq' : i.val = q + j.val := congrArg Fin.val h
    omega
  rw [eq]
  obtain ⟨_,_,done⟩ := routed x uv (right q) r b t
    (fun e => pure (join (sign x (uv ∘ left q) a (fun _ => .unused)) e))
  rw [fresh] at done
  exact done

/-- Each weight setting fixes a profile per history. The peer can use
    the public key and public pairs when choosing the requests. -/
structure Branch (q : Nat) where
  first : Profile
  second : Profile
  peer : PeerPair q

def Branch.clean (a : Branch q) (x : Scalar) (uv : Fin q → Scalar × Scalar) : Prop :=
  (a.peer (x • generator) (publish ∘ uv)).clean a.first a.second x uv

def Branch.result (a : Branch q) (x : Scalar) (uv : Fin q → Scalar × Scalar) : Scalar :=
  (a.peer (x • generator) (publish ∘ uv)).output a.first a.second x uv

structure Plan (q : Nat) where
  a : Branch q
  b : Branch q
  join : Scalar → Scalar → Scalar

def Plan.run (p : Plan q) : Adversary (q+q) := fun X pairs => do
  let d ← route (left q) (translate p.a.first p.a.second p.a.peer X (pairs ∘ left q))
  let e ← route (right q) (translate p.b.first p.b.second p.b.peer X (pairs ∘ right q))
  return p.join d e

def Plan.result (p : Plan q) (x : Scalar) (uv : Fin (q+q) → Scalar × Scalar) : Scalar :=
  p.join (p.a.result x (uv ∘ left q)) (p.b.result x (uv ∘ right q))

def Plan.clean (p : Plan q) (x : Scalar) (uv : Fin (q+q) → Scalar × Scalar) : Prop :=
  p.a.clean x (uv ∘ left q) ∧ p.b.clean x (uv ∘ right q)

/-- There are 4q+1 targets including the shared public key. -/
theorem cost (p : Plan q) (X : Point) (pairs : Fin (q+q) → Point × Point) :
    (solver p.run X pairs).IsQueryBoundP (fun _ => True) (4*q) := by
  rw [show 4*q = 2*(q+q) by omega]
  exact solver_cost _ _ _

theorem solve_iff (p : Plan q) (x : Scalar) (uv : Fin (q+q) → Scalar × Scalar)
    (ok : p.clean x uv) :
    (simulateQ (logs (x • generator) (publish ∘ uv))
      (solver p.run (x • generator) (publish ∘ uv))).run = (x,List.ofFn uv) ↔
      p.result x uv = x := by
  have eq := solve_correct x uv (p.run (x • generator) (publish ∘ uv))
    (fun _ => .unused) (fun _ => trivial)
  have run : sign x uv (p.run (x • generator) (publish ∘ uv)) (fun _ => .unused) =
      p.result x uv := by
    unfold Plan.run
    rw [separate]
    exact congrArg₂ p.join (exact_runs _ _ _ _ _ ok.1) (exact_runs _ _ _ _ _ ok.2)
  rw [run] at eq
  simpa only [solver,List.finRange,List.map_ofFn,Function.comp_def] using eq

theorem success_bound (draw : ProbComp (Scalar × (Fin (q+q) → Scalar × Scalar)))
    (coins : ProbComp (Plan q)) :
    let game := do
      let c ← draw
      let p ← coins
      pure (c.1,c.2,p)
    Pr{let (x,uv,p) ← game}[p.result x uv = x] ≤
    Pr{let (x,uv,p) ← game}[
      (simulateQ (logs (x • generator) (publish ∘ uv))
        (solver p.run (x • generator) (publish ∘ uv))).run = (x,List.ofFn uv)] +
    Pr{let (x,uv,p) ← game}[¬ p.clean x uv] := by
  intro game
  refine le_trans ?_ (prEvent_or_le game _ _)
  apply prEvent_mono
  rintro ⟨x,uv,p⟩ win
  exact or_iff_not_imp_right.mpr fun clean => (solve_iff p x uv (not_not.mp clean)).mpr win

end
end P521.Spec.Security.MuSig.OMDL.Pools
