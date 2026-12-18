import MuSigAGMTrace

/-!
One adaptive reservation history on supplied public pairs. The opponent
gets the packed key, then the public log. It supplies representations
of the other roster entries and of the final nonce at submission time.

The bound retains wins for which the signature row is dependent. A bound
for a fresh independent challenge alone cannot discharge this event.
-/
namespace P521.Spec.Security.MuSig.AGM.Single

open OMDL SchnorrCurve OracleComp OracleSpec Live.RawChallenge.Reservations Bridge
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

variable {q : Nat}

structure Submission (q : Nat) where
  out : Output
  slot : Fin out.ctx.keys.length
  keys : Fin out.ctx.keys.length → Form q
  nonce : Form q

structure Strategy (q : Nat) where
  move : Bytes → Log → Move
  submit : Bytes → Log → Submission q

/-- The verifier supplies the honest representation. All other points
    must be represented over the generator, the key and published pairs. -/
def Represents (pk : Bytes) (X : Point) (pairs : Fin q → Point × Point)
    (log : Log) (sub : Submission q) : Prop :=
  sub.out.ctx.keys[sub.slot] = pk ∧
  (∀ j, j ≠ sub.slot → (sub.keys j).point X pairs = Replay.points sub.out.ctx.keys j) ∧
  sub.nonce.point X pairs = SchnorrCurve.point sub.out.nonce ∧
  (∀ j, j ≠ sub.slot → (sub.keys j).Supported (seen log)) ∧
  sub.nonce.Supported (seen log)

def report (sp : Profile) (pk : Bytes) (a : Strategy q) (log : Log) : Form q × Scalar :=
  let sub := a.submit pk log
  let out := sub.out
  let encoded := (eligible sp pk log out).map (fun k => k.val)
  let e := challenge sp (encoded.getD #[]) out.message out.nonce.val
  (sub.nonce.signature (Function.update sub.keys sub.slot Form.honest)
    (Form.weights sp out.ctx.keys) (tweakOffset out.ctx.tweaks) e,out.response)

/-- A later extension of the public basis leaves this equation unchanged. -/
theorem report_supported (sp : Profile) (pk : Bytes) (X : Point)
    (pairs : Fin q → Point × Point) (a : Strategy q) (log : Log)
    (rep : Represents pk X pairs log (a.submit pk log)) :
    (report sp pk a log).1.Supported (seen log) := by
  obtain ⟨_,_,_,others,nonce⟩ := rep
  apply Form.signature_supported nonce
  intro j
  by_cases eq : j = (a.submit pk log).slot
  · rw [eq,Function.update_self]
    exact fun _ _ => ⟨rfl,rfl⟩
  rw [Function.update_of_ne eq]
  exact others _ eq

def Win (sp : Profile) (d : Forgery.Key) (uv : Tape q) (a : Strategy q) : Prop :=
  let pk := pack (base d.val.val)
  let log := playLog sp d.val uv (a.move pk) q le_rfl [] []
  let sub := a.submit pk log
  wins sp pk log sub.out = true ∧
    Represents pk (d.val • generator) (OMDL.publish ∘ uv) log sub

def fullRank (sp : Profile) (d : Forgery.Key) (uv : Tape q) (a : Strategy q) : Prop :=
  let pk := pack (base d.val.val)
  Independent (report sp pk a) (recorded sp d.val uv (a.move pk))

theorem win_equation (sp : Profile) (d : Forgery.Key) (uv : Tape q) (a : Strategy q)
    (win : Win sp d uv a) :
    let pk := pack (base d.val.val)
    Equation (report sp pk a) d.val uv (recorded sp d.val uv (a.move pk)) := by
  intro pk
  obtain ⟨won,slot,others,commitment,_,_⟩ := win
  obtain ⟨k,eligibleKey,eq⟩ := Form.wins_eval slot others commitment won
  unfold Equation
  rw [recorded_exact sp d.val d.property]
  simp only [report,pk,eligibleKey,Option.map_some,Option.getD_some]
  exact eq

/-- Only the challenger knows the key and nonce scalars. -/
def solver (sp : Profile) (a : Strategy q) (X : Point)
    (pairs : Fin q → Point × Point) : DLog q Solution :=
  let pk := (raw X).getD #[]
  run sp X pairs (report sp pk a) (trace sp pk pairs (a.move pk) q le_rfl [] [])
    Finset.univ (fun _ => blank) Finset.univ (fun _ => 0)

theorem solver_cost (sp : Profile) (a : Strategy q) (X : Point)
    (pairs : Fin q → Point × Point) :
    (solver sp a X pairs).IsQueryBoundP (fun _ => True) (2*q) := by
  rw [two_mul]
  simpa only [solver,Finset.card_univ,Fintype.card_fin] using
    run_cost sp X pairs (report sp ((raw X).getD #[]) a)
      (trace sp ((raw X).getD #[]) pairs (a.move ((raw X).getD #[])) q le_rfl [] [])
      Finset.univ (fun _ => blank) Finset.univ (fun _ => 0) (Finset.Subset.refl _)

def Solved (sp : Profile) (d : Forgery.Key) (uv : Tape q) (a : Strategy q) : Prop :=
  let X := d.val • generator
  let pairs := OMDL.publish ∘ uv
  (simulateQ (logs X pairs) (solver sp a X pairs)).run = (d.val,List.ofFn uv)

theorem solver_correct (sp : Profile) (d : Forgery.Key) (uv : Tape q) (a : Strategy q)
    (win : Win sp d uv a) (rank : fullRank sp d uv a) : Solved sp d uv a := by
  simp only [Solved,solver,generator_raw _ d.property,Option.getD_some]
  exact run_correct _ _ _ _ _ _ _ _ _ (by simp) (win_equation sp d uv a win) rank

/-- Sample the profile and peer independently of the challenge scalars.
    Count rank failure only when a represented, fresh signature verifies. -/
theorem success_bound (draw : ProbComp (Forgery.Key × Tape q))
    (coins : ProbComp (Profile × Strategy q)) :
    let game := do
      let c ← draw
      let a ← coins
      pure (c.1,c.2,a.1,a.2)
    Pr{let (d,uv,sp,a) ← game}[Win sp d uv a] ≤
      Pr{let (d,uv,sp,a) ← game}[Solved sp d uv a] +
      Pr{let (d,uv,sp,a) ← game}[Win sp d uv a ∧ ¬ fullRank sp d uv a] := by
  intro game
  refine le_trans ?_ (prEvent_or_le game _ _)
  apply prEvent_mono
  rintro ⟨d,uv,sp,a⟩ win
  by_cases rank : fullRank sp d uv a
  · exact Or.inl (solver_correct sp d uv a win rank)
  exact Or.inr ⟨win,rank⟩

end
end P521.Spec.Security.MuSig.AGM.Single
