import MuSigShare
import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
The signing step in the two-nonce one-more discrete logarithm reduction
of Nick, Ruffing and Seurin (ePrint 2020/1261).
The challenger supplies one public key and q public pairs. The player can
interleave requests after public validation, including replays on the same
pair. It sees the share but has no access to the log oracle.

The player must still obtain the individual key scalar. The reduction
below does not derive that scalar from an aggregate forgery, or simulate
the nonce derivation and public validation stages of the byte game.
-/

namespace P521.Spec.Security.MuSig.OMDL

open SchnorrCurve OracleComp OracleSpec
noncomputable section

set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {q : Nat}

structure Coeff where
  b : Scalar
  ea : Scalar
  deriving DecidableEq

def Coeff.share (a : Coeff) (x : Scalar) (uv : Scalar × Scalar) : Scalar :=
  uv.1 + a.b * uv.2 + a.ea * x

def publish (uv : Scalar × Scalar) : Point × Point :=
  (uv.1 • generator,uv.2 • generator)

/-- Every query includes a representation in the challenge basis.
    It uses only the key and one designated pair. -/
structure Linear (q : Nat) where
  i : Fin q
  key : Scalar
  first : Scalar
  second : Scalar

def Linear.point (l : Linear q) (X : Point) (pairs : Fin q → Point × Point) : Point :=
  l.first • (pairs l.i).1 + l.second • (pairs l.i).2 + l.key • X

def Coeff.request (a : Coeff) (i : Fin q) : Linear q := ⟨i,a.ea,1,a.b⟩

/-- The discrete logarithm is confined to the oracle implementation. -/
def logs (X : Point) (pairs : Fin q → Point × Point) : QueryImpl (Linear q →ₒ Scalar) Id :=
  ⟨fun l => (generator_bijective.2 (l.point X pairs)).choose⟩

theorem logs_correct (x : Scalar) (uv : Fin q → Scalar × Scalar) (l : Linear q) :
    logs (x • generator) (publish ∘ uv) l =
      l.first * (uv l.i).1 + l.second * (uv l.i).2 + l.key * x := by
  apply generator_bijective.1
  refine (generator_bijective.2 (l.point (x • generator) (publish ∘ uv))).choose_spec.trans ?_
  simp only [Linear.point,Function.comp_apply,publish,add_smul,mul_smul]

theorem share_correct (x : Scalar) (uv : Fin q → Scalar × Scalar) (i : Fin q) (a : Coeff) :
    logs (x • generator) (publish ∘ uv) (a.request i) = a.share x (uv i) := by
  rw [logs_correct]
  simp [Coeff.request,Coeff.share]

/-- An accepted row determines the same answer directly from public points. -/
theorem checked_row {t : ShareRow} {X : Point} {pairs : Fin q → Point × Point}
    {i : Fin q} (ok : t.accepts X (pairs i).1 (pairs i).2) :
    logs X pairs (Coeff.request ⟨t.binding,t.coefficient⟩ i) = t.value := by
  apply generator_bijective.1
  refine (generator_bijective.2 _).choose_spec.trans ?_
  change _ = t.value • generator
  rw [ShareRow.equation ok]
  simp [Linear.point,Coeff.request]

/-- At a validated slot, serializing the answer gives the draft response
    and passes the draft's local check. -/
theorem local_share (g : Roster) (r : Round) (j w : Nat) (x : Scalar)
    (uv : Fin q → Scalar × Scalar) (i : Fin q) (hx : x ≠ 0)
    (key : g.keys[j]? = some (pack (base x.val)))
    (pair : r.pairs[j]? = some (base (uv i).1.val,base (uv i).2.val))
    (weight : g.weights[j]? = some w) :
    let a : Coeff := ⟨r.binding,r.challenge*w⟩
    let z : Scalar := logs (x • generator) (publish ∘ uv) (a.request i)
    z.val = response (((uv i).1.val + r.binding * (uv i).2.val) % n) r.challenge (w*x.val) ∧
      checkShare g r j (be 66 z.val) = some z.val := by
  intro a z
  have eq : z.val = response (((uv i).1.val + r.binding * (uv i).2.val) % n)
      r.challenge (w*x.val) := by
    unfold z
    rw [share_correct,response,← ZMod.val_natCast]
    congr 1
    simp only [a,Coeff.share,Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,
      ZMod.natCast_zmod_val,mul_assoc]
  rw [eq]
  exact ⟨rfl,local_response _ _ _ _ _ _ _ ⟨Nat.pos_of_ne_zero (by simpa using hx),x.val_lt⟩
    (uv i).1.val_lt (uv i).2.val_lt key pair weight⟩

/-- Store the independent equations already answered for a handle. -/
inductive Slot where
  | unused
  | once (a : Coeff) (z : Scalar)
  | twice (a : Coeff) (z : Scalar) (b : Coeff) (w : Scalar) (ne : b.b ≠ a.b)

def Slot.valid (x : Scalar) (uv : Scalar × Scalar) : Slot → Prop
  | .unused => True
  | .once a z => z = a.share x uv
  | .twice a z b w _ => z = a.share x uv ∧ w = b.share x uv

def Slot.remaining : Slot → Nat
  | .unused => 2
  | .once .. => 1
  | .twice .. => 0

abbrev DLog (q : Nat) := OracleComp (Linear q →ₒ Scalar)

/-- With the key scalar in hand, one equation leaves only the second
    log to query. Two distinct bindings determine both logs. -/
def Slot.recover (x : Scalar) (i : Fin q) : Slot → DLog q (Scalar × Scalar)
  | .unused => do
    let u ← OracleSpec.query (spec := Linear q →ₒ Scalar) ⟨i,0,1,0⟩
    let v ← OracleSpec.query (spec := Linear q →ₒ Scalar) ⟨i,0,0,1⟩
    return (u,v)
  | .once a z => do
    let v ← OracleSpec.query (spec := Linear q →ₒ Scalar) ⟨i,0,0,1⟩
    return (z - a.ea*x - a.b*v,v)
  | .twice a z b w _ =>
    let v := ((w - b.ea*x) - (z - a.ea*x)) / (b.b - a.b)
    pure (z - a.ea*x - a.b*v,v)

theorem Slot.recover_correct (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (i : Fin q) (s : Slot) (ok : s.valid x (uv i)) :
    (simulateQ (logs (x • generator) (publish ∘ uv)) (s.recover x i)).run = uv i := by
  cases s with
  | unused =>
    simp [recover,logs_correct]
    rfl
  | once a z =>
    change z = _ at ok
    simp [recover,logs_correct,ok,Coeff.share]
    simp [Id.run]
  | twice a z b w ne =>
    obtain ⟨rfl,rfl⟩ := ok
    simp only [recover,simulateQ_pure,Id.run_pure,Coeff.share,add_sub_cancel_right,
      add_sub_add_left_eq_sub,← sub_mul,mul_div_cancel_left₀ _ (sub_ne_zero.mpr ne),
      Prod.mk.eta]

theorem Slot.recover_cost (x : Scalar) (i : Fin q) (s : Slot) :
    (s.recover x i).IsQueryBoundP (fun _ => True) s.remaining := by
  cases s <;> simp [recover,remaining]

abbrev Table (q : Nat) := Fin q → Slot

def budget (t : Table q) : Nat := ∑ i, (t i).remaining

def complete (x : Scalar) (t : Table q) (is : List (Fin q)) : DLog q (List (Scalar × Scalar)) :=
  is.mapM fun i => (t i).recover x i

theorem complete_cost (x : Scalar) (t : Table q) (is : List (Fin q)) :
    (complete x t is).IsQueryBoundP (fun _ => True) (is.map fun i => (t i).remaining).sum := by
  induction is with
  | nil => simp [complete]
  | cons i is ih =>
    rw [complete,List.mapM_cons,List.map_cons,List.sum_cons]
    apply isQueryBoundP_bind (Slot.recover_cost x i _)
    intro a _
    exact isQueryBoundP_bind (m := 0) ih (by simp)

theorem complete_correct (x : Scalar) (uv : Fin q → Scalar × Scalar) (t : Table q)
    (ok : ∀ i, (t i).valid x (uv i)) (is : List (Fin q)) :
    (simulateQ (logs (x • generator) (publish ∘ uv)) (complete x t is)).run = is.map uv := by
  induction is with
  | nil => simp [complete]
  | cons i is ih =>
    rw [complete,List.mapM_cons,simulateQ_bind,Id.run_bind,Slot.recover_correct x uv i _ (ok i),
      simulateQ_bind,Id.run_bind,simulateQ_pure,Id.run_pure,List.map_cons]
    exact congrArg (List.cons _) ih

/-- An exact replay uses its cached answer. Reject any further request
    unless it supplies an independent second binding. -/
inductive Action where
  | reply (answer : Option Scalar)
  | read (save : Scalar → Slot)

def Slot.plan (a : Coeff) : Slot → Action
  | .unused => .read (.once a)
  | .once b w =>
    if ne : a.b ≠ b.b then .read (fun z => .twice b w a z ne)
    else .reply (if a = b then some w else none)
  | .twice b w c y _ =>
    .reply (if a = b then some w else if a = c then some y else none)

private theorem read_valid {a : Coeff} {s : Slot} {save : Scalar → Slot}
    (h : s.plan a = .read save) :
    (∀ z, (save z).remaining + 1 = s.remaining) ∧
    ∀ x uv, s.valid x uv → (save (a.share x uv)).valid x uv := by
  cases s with
  | unused => cases h; exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩
  | once b w =>
    simp only [Slot.plan] at h
    split at h
    · cases h
      exact ⟨fun _ => rfl,fun _ _ ok => ⟨ok,rfl⟩⟩
    contradiction
  | twice => contradiction

private theorem read_cost {t : Table q} {a : Coeff} {i : Fin q} {save : Scalar → Slot}
    (h : (t i).plan a = .read save) (z : Scalar) :
    budget (Function.update t i (save z)) + 1 = budget t := by
  have step := (read_valid h).1 z
  unfold budget
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => (t j).remaining) (Finset.mem_univ i),
    Function.update_self,add_right_comm,step]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

abbrev Player (q : Nat) := OracleComp ((Fin q × Coeff) →ₒ Option Scalar) Scalar

/-- The same public policy drives both the secret-key signer and the
    solver. Only the source of a new answer and the final step vary. -/
def play {m : Type → Type} [Monad m] {α : Type}
    (read : Fin q → Coeff → m Scalar) (finish : Scalar → Table q → m α)
    (p : Player q) : Table q → m α :=
  OracleComp.construct (spec := (Fin q × Coeff) →ₒ Option Scalar)
    (C := fun _ => Table q → m α) finish (fun r _ next t =>
      match (t r.1).plan r.2 with
      | .reply z => next z t
      | .read save => do
        let z ← read r.1 r.2
        next (some z) (Function.update t r.1 (save z))) p

def sign (x : Scalar) (uv : Fin q → Scalar × Scalar) (p : Player q) : Table q → Scalar :=
  play (m := Id) (α := Scalar) (fun i a => pure (a.share x (uv i))) (fun d _ => pure d) p

abbrev Solution := Scalar × List (Scalar × Scalar)

def solve (p : Player q) : Table q → DLog q Solution :=
  play (fun i a => OracleSpec.query (spec := Linear q →ₒ Scalar) (a.request i))
    (fun d t => Prod.mk d <$> complete d t (List.finRange q)) p

theorem solve_cost (p : Player q) (t : Table q) :
    (solve p t).IsQueryBoundP (fun _ => True) (budget t) := by
  induction p using OracleComp.inductionOn generalizing t with
  | pure d =>
    simp only [solve,play,construct_pure,isQueryBoundP_map_iff]
    simpa [List.finRange,Function.comp_def,List.sum_ofFn,budget] using
      complete_cost d t (List.finRange q)
  | query_bind r k ih =>
    simp only [solve,play,construct_query_bind]
    split
    · exact ih _ _
    · rename_i save h
      have pos : 0 < budget t := by
        have := read_cost h 0
        omega
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨Or.inr pos,fun z => ?_⟩
      simp only [ite_true]
      rw [← read_cost h z,Nat.add_sub_cancel]
      exact ih _ _

theorem solve_correct (x : Scalar) (uv : Fin q → Scalar × Scalar) (p : Player q) (t : Table q)
    (ok : ∀ i, (t i).valid x (uv i)) :
    (simulateQ (logs (x • generator) (publish ∘ uv)) (solve p t)).run =
      (x,(List.finRange q).map uv) ↔ sign x uv p t = x := by
  induction p using OracleComp.inductionOn generalizing t with
  | pure d =>
    simp only [solve,play,construct_pure,simulateQ_map,Id.run_map,Prod.mk.injEq]
    refine ⟨And.left,fun win => ⟨win,?_⟩⟩
    change d = x at win
    subst d
    exact complete_correct x uv t ok _
  | query_bind r k ih =>
    simp only [sign,solve,play,construct_query_bind]
    split
    · exact ih _ _ ok
    · rename_i save h
      rw [simulateQ_bind,simulateQ_spec_query,Id.run_bind,share_correct]
      apply ih
      intro i
      by_cases hi : i = r.1
      · subst i
        rw [Function.update_self]
        exact (read_valid h).2 _ _ (ok _)
      rw [Function.update_of_ne hi]
      exact ok i

/-- The solver receives only public points. The key and two challenges
    per pair give 2q+1 target logs, including pairs the player never uses. -/
abbrev Adversary (q : Nat) := Point → (Fin q → Point × Point) → Player q

def solver (a : Adversary q) (X : Point) (pairs : Fin q → Point × Point) : DLog q Solution :=
  solve (a X pairs) (fun _ => .unused)

/-- The budget holds on every path, even with incorrect log answers. -/
theorem solver_cost (a : Adversary q) (X : Point) (pairs : Fin q → Point × Point) :
    (solver a X pairs).IsQueryBoundP (fun _ => True) (2*q) := by
  simpa [solver,budget,Slot.remaining,mul_comm] using solve_cost (a X pairs) (fun _ => .unused)

/-- Pre-sample the player's random tape. Subsequent choices of handle,
    binding and weighted challenge can depend on every previous reply. -/
theorem success_eq (draw : ProbComp (Scalar × (Fin q → Scalar × Scalar)))
    (coins : ProbComp (Adversary q)) :
    Pr{let c ← draw; let a ← coins}[
      sign c.1 c.2 (a (c.1 • generator) (publish ∘ c.2)) (fun _ => .unused) = c.1] =
    Pr{let c ← draw; let a ← coins}[
      (simulateQ (logs (c.1 • generator) (publish ∘ c.2))
        (solver a (c.1 • generator) (publish ∘ c.2))).run = (c.1,List.ofFn c.2)] := by
  apply prEvent_bind_congr_of_support
  intro c _
  apply prEvent_congr_of_support
  intro a _
  simpa [solver,List.finRange,Function.comp_def] using
    (solve_correct c.1 c.2 (a (c.1 • generator) (publish ∘ c.2))
      (fun _ => .unused) (fun _ => trivial)).symm

end
end P521.Spec.Security.MuSig.OMDL
