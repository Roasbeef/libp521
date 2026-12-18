import MuSigOracleShare

/-!
Give a peer a public key and a table of public nonce pairs. It can
choose which handle to claim next after seeing every earlier reply.
A failed claim or signing attempt also consumes that handle. This
interface combines claim and attempt in one request. The draw of
the pairs is separate from evaluating the signing requests.
-/
namespace P521.Spec.Security.MuSig.OMDL.Checked

open SchnorrCurve OracleComp OracleSpec
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {q : Nat}

abbrev Requests (q : Nat) := OracleComp ((Fin q × SigningRequest) →ₒ Option Bytes) Scalar
abbrev Peer (q : Nat) := Point → (Fin q → Point × Point) → Requests q

/-- Zero has no packed representation. The corresponding request
    cannot issue a share. Otherwise invoke the draft byte algorithms. -/
def answer (sp : Profile) (x : Scalar) (uv : Scalar × Scalar) (s : SigningRequest) :
    Option Bytes :=
  if x = 0 ∨ uv.1 = 0 ∨ uv.2 = 0 then none
  else
    let r : Reservation := ⟨pack (base x.val),uv.1.val,uv.2.val⟩
    let t := (claim (some r) s.group s.slot s.bound).2
    (attempt sp t x.val s.msg s.pairs).2

def real (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p : Requests q) : Finset (Fin q) → Scalar :=
  OracleComp.construct (spec := (Fin q × SigningRequest) →ₒ Option Bytes)
    (C := fun _ => Finset (Fin q) → Scalar) (fun d _ => d) (fun r _ next live =>
      if r.1 ∈ live then next (answer sp x (uv r.1) r.2) (live.erase r.1)
      else next none live) p

def compile (sp : Profile) (X : Point) (pairs : Fin q → Point × Point)
    (p : Requests q) : Finset (Fin q) → Player q :=
  OracleComp.construct (spec := (Fin q × SigningRequest) →ₒ Option Bytes)
    (C := fun _ => Finset (Fin q) → Player q) (fun d _ => pure d) (fun r _ next live =>
      if r.1 ∈ live then r.2.playerShare sp X pairs r.1 (fun z => next z (live.erase r.1))
      else next none live) p

/-- Public validation succeeds exactly when the draft releases the
    corresponding share, including the zero-point rejection cases. -/
theorem answer_eq (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (i : Fin q) (s : SigningRequest) :
    answer sp x (uv i) s =
      (s.coefficients sp (x • generator) (publish (uv i))).map
        (fun a => be 66 (a.share x (uv i)).val) := by
  have vanish : raw ((0 : Scalar) • generator) = none := by rw [zero_smul Scalar generator]; rfl
  unfold answer
  split
  · rename_i bad
    rcases bad with hx | hu | hv
    · simp [SigningRequest.coefficients,hx,vanish]
    · simp [SigningRequest.coefficients,publish,hu,vanish]
    · simp [SigningRequest.coefficients,publish,hv,vanish]
  · rename_i ok
    simp only [not_or] at ok
    rw [← s.oracleShare_exact sp x uv i ok.1 ok.2.1 ok.2.2]
    unfold SigningRequest.oracleShare
    simp only [Function.comp_apply]
    cases s.coefficients sp (x • generator) (publish (uv i))
    · rfl
    · rw [simulateQ_bind,simulateQ_spec_query,Id.run_bind,share_correct]
      rfl

private theorem one (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (i : Fin q) (s : SigningRequest) (t : Table q) (unused : t i = .unused)
    (next : Option Bytes → Player q) :
    ∃ t' : Table q, (∀ j, j ≠ i → t' j = t j) ∧
      sign x uv (s.playerShare sp (x • generator) (publish ∘ uv) i next) t =
        sign x uv (next (answer sp x (uv i) s)) t' := by
  rw [answer_eq sp x uv i]
  unfold SigningRequest.playerShare
  simp only [Function.comp_apply]
  cases s.coefficients sp (x • generator) (publish (uv i)) with
  | none => exact ⟨t,fun _ _ => rfl,rfl⟩
  | some a =>
    refine ⟨Function.update t i (.once a (a.share x (uv i))),
      fun j hj => Function.update_of_ne hj _ _,?_⟩
    simp only [sign,play,construct_query_bind,unused,Slot.plan]
    rfl

theorem compile_exact (sp : Profile) (x : Scalar) (uv : Fin q → Scalar × Scalar)
    (p : Requests q) (live : Finset (Fin q)) (t : Table q)
    (free : ∀ i ∈ live, t i = .unused) :
    sign x uv (compile sp (x • generator) (publish ∘ uv) p live) t = real sp x uv p live := by
  induction p using OracleComp.inductionOn generalizing live t with
  | pure d => simp [compile,real,sign,play]; rfl
  | query_bind r k ih =>
    simp only [compile,real,construct_query_bind]
    split
    · rename_i present
      obtain ⟨t',same,step⟩ := one sp x uv r.1 r.2 t (free _ present)
        (fun z => compile sp (x • generator) (publish ∘ uv) (k z) (live.erase r.1))
      refine step.trans (ih _ _ t' ?_)
      intro j hj
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp hj
      exact (same j ne).trans (free j h)
    · exact ih none live t free

def translate (sp : Profile) (a : Peer q) : Adversary q :=
  fun X pairs => compile sp X pairs (a X pairs) Finset.univ

theorem success_eq (sp : Profile) (draw : ProbComp (Scalar × (Fin q → Scalar × Scalar)))
    (coins : ProbComp (Peer q)) :
    Pr{let c ← draw; let a ← coins}[
      real sp c.1 c.2 (a (c.1 • generator) (publish ∘ c.2)) Finset.univ = c.1] =
    Pr{let c ← draw; let a ← coins}[
      (simulateQ (logs (c.1 • generator) (publish ∘ c.2))
        (solver (translate sp a) (c.1 • generator) (publish ∘ c.2))).run =
          (c.1,List.ofFn c.2)] := by
  have eq := OMDL.success_eq draw (translate sp <$> coins)
  simp only [monad_norm] at eq ⊢
  refine Eq.trans ?_ eq
  apply prEvent_bind_congr_of_support
  intro c _
  apply prEvent_bind_congr_of_support
  intro a _
  exact congrArg (fun z => prEvent (pure (z = c.1) : ProbComp Prop))
    (compile_exact sp c.1 c.2 (a (c.1 • generator) (publish ∘ c.2)) Finset.univ
      (fun _ => .unused) (fun _ _ => rfl)).symm

end
end P521.Spec.Security.MuSig.OMDL.Checked
