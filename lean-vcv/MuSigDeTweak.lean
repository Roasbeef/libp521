import MuSigRosterEquation

/-!
A challenge fork fixes the packed aggregate, but need not fix the
roster or the tweaks. Recover the two base aggregates separately.
Only the public submission and the two fork traces are needed here.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Replay

open OracleComp OracleSpec SchnorrCurve FiatShamir AggregateFork
open SchnorrRoute (Raw)
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {tail : Nat} {σ : Type}

local instance : UniformAnswerMeasure (Unit →ₒ Scalar) :=
  UniformAnswerMeasure.ofFiniteNonempty _
local instance : SampleableType Scalar := SampleableType.ofFintype _

def baseLog (z : Scalar) (x : Trace) : Scalar :=
  z - tweakOffset x.forgery.2.2.tweaks

def members (x : Trace) := x.forgery.2.2.roster.getD []

private theorem eligible_key {sp : Profile} {pk : Bytes} {past : Log} {out : Output}
    {k : PackedPoint} (ok : eligible sp pk past out = some k) :
    pk ∈ out.ctx.keys ∧ ∃ g, build sp out.ctx = some g ∧ k.val = g.pk := by
  unfold eligible at ok
  obtain ⟨_,guarded,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨g,built,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨by by_contra no; simp [guard,no] at guarded,g,built,?_⟩
  unfold SchnorrAdapter.decode decodePoint at ok
  split at ok
  · contradiction
  · exact (congrArg Subtype.val (Option.some.inj ok)).symm

theorem baseLog_correct {sp : Profile} {d : Forgery.Key} {a : Opponent tail σ}
    {count : Nat} {x : Trace} {z : Scalar} (path : historyOf sp d a count x)
    (solved : z • generator = lift x.target.2.1) :
    pack (base d.val.val) ∈ members x ∧
      baseLog z x • generator = weightedKeys sp (members x) := by
  obtain ⟨past,mem,out,key,s,t,next,last,e,_,_,ok,_,wire,_⟩ := path
  obtain ⟨member,g,built,hk⟩ := eligible_key ok
  simp only [members,baseLog,Fork.Trace.target,wire,Option.getD_some] at solved ⊢
  change z • generator = point key at solved
  rw [sub_smul,solved,build_equation built hk,add_sub_cancel_right]
  exact ⟨member,rfl⟩

def forks (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count q qOut : Nat) :=
  replay (wrap (compile sp.id (submit sp d a count))) (count*(q+1)+qOut)

def accepted (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ) (count : Nat) :=
  Pr{let z ← (simulateQ (Bytes →ₒ Raw tail).romImpl (trial sp d a count)).run ∅}[z.1 = true]

def removed (sp : Profile) (pk : Bytes) (z : Scalar) (x : Trace) : Prop :=
  pk ∈ members x ∧ baseLog z x • generator = weightedKeys sp (members x)

theorem both_rosters (sp : Profile) (d : Forgery.Key) (a : Opponent tail σ)
    (count q qOut : Nat) (cost : a.bounded sp.id q qOut) :
    let Q := count*(q+1)+qOut
    let ε := accepted sp d a count - ↑(Q+1)*drawEpsilon
    ε * (ε / (Q+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let result ← forks sp d a count q qOut}[success result ∧
        ∃ x y, result = some (x,y) ∧ removed sp (pack (base d.val.val)) (extract x y) x ∧
          removed sp (pack (base d.val.val)) (extract x y) y] := by
  intro Q ε
  refine (aggregate_bound sp d a count q qOut cost).trans (prEvent_mono _ _ _ ?_)
  rintro r ⟨win,x,y,rfl,hx,hy⟩
  refine ⟨win,x,y,rfl,?_⟩
  obtain ⟨u,v,e,f,eq,same,_,_,_,_,_,log⟩ := win
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact ⟨baseLog_correct hx log,baseLog_correct hy (by rw [← same]; exact log)⟩

/-- Count only wins under a particular final roster. All intermediate
    rosters and the final tweaks, message and nonce remain adaptive.
    An empty list fails the membership guard before verification. -/
def focus (keys : List Bytes) (a : Opponent tail σ) : Opponent tail σ :=
  {a with output := fun past mem => (fun out =>
     if out.ctx.keys = keys then out
     else {out with ctx := {out.ctx with keys := []}}) <$> a.output past mem}

theorem focus_cost {a : Opponent tail σ} {id : String} {q qOut : Nat}
    (cost : a.bounded id q qOut) (keys : List Bytes) :
    (focus keys a).bounded id q qOut := by
  refine ⟨cost.1,fun log mem => ?_⟩
  simpa only [focus,isQueryBoundP_map_iff] using cost.2 log mem

private theorem focus_target {sp : Profile} {d : Forgery.Key} {a : Opponent tail σ}
    {keys : List Bytes} {count : Nat} {x : Trace}
    (path : historyOf sp d (focus keys a) count x) : members x = keys := by
  obtain ⟨past,mem,out,key,s,t,next,last,e,_,ho,ok,_,wire,_⟩ := path
  have belongs := (eligible_key ok).1
  have h := mem_support_of_mem_support_simulateQ_run _ _ _
    (mem_support_of_mem_support_simulateQ_run _ _ _ ho)
  simp only [members,wire,Option.getD_some]
  simp only [focus,support_map,Set.mem_image] at h
  obtain ⟨u,_,eq⟩ := h
  split at eq
  · subst out; assumption
  · subst out; simp at belongs

def readLog : Option (Trace × Trace) → Scalar × Scalar
  | none => (0,0)
  | some (x,y) => (extract x y,tweakOffset x.forgery.2.2.tweaks)

/-- The second fork may choose a different offset. Only the first
    offset is subtracted from the common aggregate's logarithm. -/
theorem focused_bound (keys : List Bytes) (sp : Profile) (d : Forgery.Key)
    (a : Opponent tail σ) (count q qOut : Nat) (cost : a.bounded sp.id q qOut) :
    let Q := count*(q+1)+qOut
    let ε := accepted sp d (focus keys a) count - ↑(Q+1)*drawEpsilon
    ε * (ε / (Q+1 : ℝ≥0∞) - (n : ℝ≥0∞)⁻¹) ≤
      Pr{let z ← readLog <$> forks sp d (focus keys a) count q qOut}[
        (z.1-z.2) • generator = weightedKeys sp keys] := by
  intro Q ε
  rw [prEvent_map]
  refine (aggregate_bound sp d _ count q qOut (focus_cost cost keys)).trans (prEvent_mono _ _ _ ?_)
  rintro r ⟨win,x,y,rfl,hx,_⟩
  obtain ⟨u,v,e,f,eq,_,_,_,_,_,_,log⟩ := win
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact (baseLog_correct hx log).2.trans (congrArg (weightedKeys sp) (focus_target hx))

end
end P521.Spec.Security.MuSig.Live.RawChallenge.Reservations.Replay
