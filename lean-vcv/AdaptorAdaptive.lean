import AdaptorPair

/-!
An adaptive player has access to signing and pre-signing on both sides
of a single challenge. The solver knows the signing key and answers the
actual byte algorithms. It learns only the public challenge point.
-/
namespace P521.Spec.Security.AdaptorAdaptive

open SchnorrCurve OracleComp OracleSpec DiffieHellman
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 2048
set_option maxHeartbeats 300000
set_option maxRecDepth 6000

private theorem guarded {p : Prop} [Decidable p] {u : Unit} :
    guard p = some u ↔ p := by
  cases u
  by_cases h : p <;> simp [guard,h]

private theorem parse {sp : Profile} {pk m sig : Bytes} {row : Equation}
    (ok : equation sp pk m sig = some row) :
    (∃ q, Batch.packedPoint pk q) ∧ pk.size = 66 ∧
    (∃ q, Batch.packedPoint (sig.extract 0 66) q) ∧ (sig.extract 0 66).size = 66 ∧
    sig = sig.extract 0 66 ++ be 66 (num (sig.extract 66 132) : Scalar).val := by
  simp only [equation,guarded,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,size,key,hk,nonce,hr,_,small,_⟩ := ok
  have width : pk.size = 66 := by rw [← (unpack_sound _ _ hk).1]; simp [pack,be]
  refine ⟨packed_of_unpack _ _ hk,width,packed_of_unpack _ _ hr,by simp [size],?_⟩
  have response := Triple.be_num (sig.extract 66 132)
  rw [show (sig.extract 66 132).size = 66 by simp [size]] at response
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt small,response,Array.extract_append_extract]
  exact (Array.extract_eq_self_of_le (ge_of_eq size.symm)).symm

theorem issued_valid {sp : Profile} {sk pk m aux tp pre : Bytes}
    (key : publicX sk = some pk) (issued : preSign sp sk m aux tp = some pre) :
    preVerify sp pk m tp pre = true := by
  simp only [preSign,key,guarded,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at issued
  obtain ⟨_,rfl,_,_,_,_,_,_,_,_,_,ok,rfl⟩ := issued
  exact ok

def recover (pre sig : Bytes) : Scalar :=
  (num (sig.extract 66 132) : Scalar) - (num (pre.extract 66 132) : Scalar)

/-- Only the accepted bytes determine the two scalars and common point. -/
theorem extract_matched {sp : Profile} {t : Point} {pk m tp pre sig : Bytes}
    (wire : raw t = some tp) (first : preVerify sp pk m tp pre = true)
    (last : verify sp pk m sig = true) (same : sig.extract 0 66 = pre.extract 0 66) :
    recover pre sig • generator = t ∧
    extract pre sig tp = some (be 66 (recover pre sig).val) := by
  cases hp : equation sp pk m pre with
  | none => simp [preVerify,hp] at first
  | some row =>
    cases hs : equation sp pk m sig with
    | none => simp [verify,hs] at last
    | some finalRow =>
      obtain ⟨key,wk,r,wr,ep⟩ := parse hp
      have es := (parse hs).2.2.2.2
      rw [same] at es
      let a : AdaptorPair.Transcript := ⟨⟨pk,wk,key⟩,m,⟨pre.extract 0 66,wr,r⟩,
        num (pre.extract 66 132),num (sig.extract 66 132)⟩
      have win : AdaptorPair.wins sp t a := by
        refine ⟨tp,wire,?_,?_⟩
        · rw [ep] at first
          exact first
        · rw [es] at last
          exact last
      have log := AdaptorPair.extract_correct win
      dsimp only [a] at log
      unfold recover
      refine ⟨log,?_⟩
      have ok := AdaptorPair.extract_wire win wire
      dsimp only [a] at ok
      exact (congrArg₂ (fun p s => extract p s tp) ep es).trans ok

/-- For an arbitrary adaptor byte string, acceptance and matching nonce
    bytes suffice for extraction. A different nonce always fails the
    executable extractor's equality check. -/
theorem extract_fails_iff {sp : Profile} {pk m tp pre sig : Bytes}
    (first : preVerify sp pk m tp pre = true) (last : verify sp pk m sig = true) :
    extract pre sig tp = none ↔ sig.extract 0 66 ≠ pre.extract 0 66 := by
  constructor
  · intro failed same
    cases h : unpack tp with
    | none => simp [preVerify,h] at first
    | some q =>
      have width : tp.size = 66 := by rw [← (unpack_sound _ _ h).1]; simp [pack,be]
      let t : PackedPoint := ⟨tp,width,packed_of_unpack _ _ h⟩
      have got := (extract_matched (raw_point t) first last same).2
      rw [failed] at got
      contradiction
  · intro diff
    by_cases size : pre.size = 132 ∧ sig.size = 132 <;> simp [extract,guard,size,diff]

abbrev Key := {d : Scalar // d ≠ 0}
local instance : Nonempty Key := ⟨⟨1,one_ne_zero⟩⟩
local instance : SampleableType Key := SampleableType.ofFintype _
local instance : SampleableType Scalar := SampleableType.ofFintype _

structure Request where
  message : Bytes
  aux : Bytes
  adaptor : Option Bytes

abbrev API := unifSpec + (Request →ₒ Option Bytes)

def answer (sp : Profile) (sk : Bytes) (q : Request) : Option Bytes :=
  match q.adaptor with
  | none => signChecked sp sk q.message q.aux
  | some tp => preSign sp sk q.message q.aux tp

/-- Every ordinary request consumes freshness, even on rejection. -/
def handler (sp : Profile) (sk : Bytes) : QueryImpl API (StateT (List Bytes) ProbComp) where
  toFun
  | .inl i => liftM (HasQuery.query (spec := unifSpec) i : ProbComp (Fin (i+1)))
  | .inr q => fun seen => pure (answer sp sk q, q.message :: seen)

structure Challenge where
  message : Bytes
  aux : Bytes
  finish : Option Bytes → Option Bytes → OracleComp API Bytes

abbrev Adversary := Bytes → OracleComp API Challenge

/-- The log and signing key belong to the experiment. The continuation
    receives only the challenge point and the pre-signature. -/
structure Trial where
  key : Key
  message : Bytes
  aux : Bytes
  signature : Bytes
  seen : List Bytes

def issue (sp : Profile) (t : Point) (d : Key) (m aux : Bytes) : Option Bytes :=
  (raw t).bind (preSign sp (be 66 d.val.val) m aux)

def play (sp : Profile) (a : Adversary) (t : Point) : ProbComp Trial := do
  let d ← $ᵗ Key
  let oracle := handler sp (be 66 d.val.val)
  let (c,seen) ← (simulateQ oracle (a (pack (base d.val.val)))).run []
  let pre := issue sp t d c.message c.aux
  let (sig,seen') ← (simulateQ oracle (c.finish (raw t) pre)).run seen
  return ⟨d,c.message,c.aux,sig,seen'⟩

def Trial.wins (x : Trial) (sp : Profile) (t : Point) : Prop :=
  x.message ∉ x.seen ∧
  verify sp (pack (base x.key.val.val)) x.message x.signature = true ∧
  ∃ pre, issue sp t x.key x.message x.aux = some pre ∧
    x.signature.extract 0 66 = pre.extract 0 66

def Trial.guess (x : Trial) (sp : Profile) (t : Point) : Scalar :=
  recover ((issue sp t x.key x.message x.aux).getD #[]) x.signature

theorem Trial.solution {x : Trial} {sp : Profile} {t : Point} (ok : x.wins sp t) :
    x.guess sp t • generator = t ∧
    ∃ tp pre, raw t = some tp ∧ issue sp t x.key x.message x.aux = some pre ∧
      extract pre x.signature tp = some (be 66 (x.guess sp t).val) := by
  obtain ⟨_,valid,pre,issued,same⟩ := ok
  obtain ⟨tp,wire,made⟩ := Option.bind_eq_some_iff.mp issued
  have pk := (generator_encode _ x.key.property).trans (generator_raw _ x.key.property)
  have h := extract_matched wire (issued_valid pk made) valid same
  simp only [Trial.guess,issued,Option.getD_some]
  exact ⟨h.1,tp,pre,wire,rfl,h.2⟩

def solver (sp : Profile) (a : Adversary) : DLogAdversary Scalar Point :=
  fun _ t => (fun x => x.guess sp t) <$> play sp a t

theorem success_le_dlog (sp : Profile) (a : Adversary) :
    Pr{let d ← $ᵗ Scalar; let x ← play sp a (d • generator)}[x.wins sp (d • generator)] ≤
      Pr{let ok ← dlogExperiment generator (solver sp a)}[ok = true] := by
  let experiment : ProbComp (Scalar × Trial) := do
    let d ← $ᵗ Scalar
    let x ← play sp a (d • generator)
    return (d,x)
  have bound := prEvent_mono experiment (fun y => y.2.wins sp (y.1 • generator))
    (fun y => y.2.guess sp (y.1 • generator) = y.1)
    (fun _ ok => generator_bijective.1 (Trial.solution ok).1)
  simpa only [experiment,dlogExperiment,solver,monad_norm,Function.comp_def,decide_eq_true_eq]
    using bound

/-- A completion may use any nonce. The experiment must have issued a
    challenge, and neither ordinary oracle may have seen its message. -/
def Trial.completes (x : Trial) (sp : Profile) (t : Point) : Prop :=
  x.message ∉ x.seen ∧
  verify sp (pack (base x.key.val.val)) x.message x.signature = true ∧
  ∃ pre, issue sp t x.key x.message x.aux = some pre

def Trial.failedExtraction (x : Trial) (sp : Profile) (t : Point) : Prop :=
  x.completes sp t ∧ ∃ tp pre, raw t = some tp ∧
    issue sp t x.key x.message x.aux = some pre ∧ extract pre x.signature tp = none

theorem Trial.residual {sp : Profile} {t : Point} {x : Trial} :
    (x.completes sp t ∧ ¬x.wins sp t) ↔ x.failedExtraction sp t := by
  constructor
  · rintro ⟨done,no⟩
    obtain ⟨fresh,valid,pre,issued⟩ := done
    obtain ⟨tp,wire,made⟩ := Option.bind_eq_some_iff.mp issued
    have pk := (generator_encode _ x.key.property).trans (generator_raw _ x.key.property)
    refine ⟨⟨fresh,valid,pre,issued⟩,tp,pre,wire,issued,(extract_fails_iff (issued_valid pk made) valid).2 ?_⟩
    exact fun same => no ⟨fresh,valid,pre,issued,same⟩
  · rintro ⟨done,tp,pre,wire,issued,none⟩
    refine ⟨done,fun win => ?_⟩
    obtain ⟨_,tp',pre',wire',issued',ok⟩ := Trial.solution win
    rw [Option.some.inj (wire'.symm.trans wire),Option.some.inj (issued'.symm.trans issued),none] at ok
    contradiction

/-- All remaining loss comes from accepted completions for which the
    executable extractor fails. We have no small bound on that term. -/
theorem completion_bound (sp : Profile) (a : Adversary) :
    Pr{let d ← $ᵗ Scalar; let x ← play sp a (d • generator)}[x.completes sp (d • generator)] ≤
      Pr{let ok ← dlogExperiment generator (solver sp a)}[ok = true] +
      Pr{let d ← $ᵗ Scalar; let x ← play sp a (d • generator)}[x.failedExtraction sp (d • generator)] := by
  let experiment : ProbComp (Scalar × Trial) := do
    let d ← $ᵗ Scalar
    let x ← play sp a (d • generator)
    return (d,x)
  have bound := prEvent_le_prEvent_add_prEvent_and_not experiment
    (fun y => y.2.completes sp (y.1 • generator)) (fun y => y.2.wins sp (y.1 • generator))
  simp only [experiment,monad_norm,Function.comp_def,Trial.residual] at bound
  have h := success_le_dlog sp a
  simp only [monad_norm,Function.comp_def] at h ⊢
  exact bound.trans (add_le_add h le_rfl)

end
end P521.Spec.Security.AdaptorAdaptive
