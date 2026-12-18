import MuSigAGMCache

/-!
Select one roster after a prefix of the shared table. The interval
before the designated challenge may contain arbitrary adaptive probes.
The same table then answers the remaining probes. Nothing here rules
out a cache hit at either designated draw.
-/
namespace P521.Spec.Security.MuSig.AGM.Shared

open OracleComp OMDL OMDL.Binding SchnorrCurve Live.RawChallenge
open Live.RawChallenge.Reservations
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

variable {q m l tail : Nat}

structure Target (q : Nat) where
  encoded : List Bytes
  keys : Fin encoded.length → Form q

def target (s : Single.Submission q) : Target q :=
  ⟨s.out.ctx.keys,Function.update s.keys s.slot Form.honest⟩

structure Cut (q l : Nat) where
  msg : Bytes
  agg : PackedPoint
  point : PackedPoint
  nonce : Form q
  offset : Scalar
  table : Fin l → Coeff
  next : Binding.Strategy

def Cut.addr (c : Cut q l) (id : String) := address id (c.msg,c.agg,c.point)

structure Plan (q m l tail : Nat) where
  src : Source tail
  past : Reads
  roster : Target q
  slot : Fin roster.encoded.length
  honest : roster.keys slot = Form.honest
  first : Fin m → Coeff
  next : Binding.Strategy
  choose : Reads → Cut q l

variable (p : Plan q m l tail)

abbrev Replies := Fin p.roster.encoded.length → ChallengeDraw

def locations := weightAddress (profile p.src p.past) p.roster.encoded

def block (u : Replies p) := install (locations p) u p.past

def probe (t : Reads) (v : ChallengeDraw) :=
  install (fun _ : Fin 1 => (p.choose t).addr p.src.id) (fun _ => v) t

/-- The peer sees the reply table. It never sees a discarded draw. -/
def finish (t : Reads) (post : Nat) : ProbComp Reads := do
  let v ← $ᵗ ChallengeDraw
  Binding.run (p.choose t).next post (probe p t v)

def sample (pre post : Nat) : ProbComp (Reads × Reads) := do
  let u ← Menu.rawWeights p.roster.encoded.length
  let t ← Binding.run p.next pre (block p u)
  let s ← finish p t post
  return (t,s)

/-- The roster digest must already have been read at the first cut.
    A weight or challenge hit is an outstanding case, not a fresh draw. -/
structure Fresh (t : Reads) : Prop where
  distinct : p.roster.encoded.Nodup
  digest : digestAddress p.src.id p.roster.encoded ∈ p.past.map Prod.fst
  weight : ∀ i, locations p i ∉ p.past.map Prod.fst
  challenge : (p.choose t).addr p.src.id ∉ t.map Prod.fst

theorem weights_read (u : Replies p) (t s : Reads) (fresh : Fresh p t)
    (preserve : Keeps (block p u) s) :
    Form.weights (profile p.src s) p.roster.encoded = Menu.weightsOf u := by
  have stable := digest_stable p.src ((install_keeps _ _ _).trans preserve) _ fresh.digest
  funext i
  have hit := preserve _ _ (install_fresh (locations p) u p.past
    (weight_injective _ _ fresh.distinct) i (fresh.weight i))
  simp only [Form.weights,hash,stable]
  exact congrArg (fun bytes => ((num bytes % 2^521 % n : Nat) : Scalar)) (expand p.src hit)

theorem challenge_read (t s : Reads) (v : ChallengeDraw) (fresh : Fresh p t)
    (preserve : Keeps (probe p t v) s) :
    let c := p.choose t
    challenge (profile p.src s) c.agg.val c.msg c.point.val = shortScalar v := by
  have hit := preserve _ _ (install_fresh (fun _ : Fin 1 => (p.choose t).addr p.src.id)
    (fun _ => v) t (fun _ _ _ => Subsingleton.elim _ _) 0 fresh.challenge)
  let x := (p.choose t).addr p.src.id
  change get x s = some v at hit
  change ((num (SchnorrRoute.rawPrefix (((get x s).getD (p.src.rest x).1,
    (p.src.rest x).2) : SchnorrRoute.Raw tail) 32) % 2^256 : Nat) : Scalar) = shortScalar v
  rw [SchnorrRoute.first32_prefix,hit,Option.getD_some]
  rfl

def Matches (t : Reads) (sub : Single.Submission q) : Prop :=
  let c := p.choose t
  target sub = p.roster ∧ sub.nonce = c.nonce ∧ sub.out.message = c.msg ∧
    sub.out.nonce = c.point ∧ tweakOffset sub.out.ctx.tweaks = c.offset

def row (t : Reads) (u : Replies p) (v : ChallengeDraw) :=
  let c := p.choose t
  c.nonce.signature p.roster.keys (Menu.weightsOf u) c.offset (shortScalar v)

/-- The designated addresses give the actual verification row, even
    if either reply has since been read again. -/
theorem report_eq (t s : Reads) (u : Replies p) (v : ChallengeDraw)
    (pk : Bytes) (a : Single.Strategy q) (log : Log)
    (fresh : Fresh p t) (before : Keeps (block p u) t) (later : Keeps (probe p t v) s)
    (matchSub : Matches p t (a.submit pk log))
    (valid : eligible (profile p.src s) pk log (a.submit pk log).out = some (p.choose t).agg) :
    (Single.report (profile p.src s) pk a log).1 = row p t u v := by
  obtain ⟨h,nonce,msg,point,off⟩ := matchSub
  have keep : Keeps (block p u) s := before.trans ((install_keeps _ _ _).trans later)
  have weights := weights_read p u t s fresh keep
  have ch := challenge_read p t s v fresh later
  let applyKeys := fun r : Target q => (p.choose t).nonce.signature r.keys
    (Form.weights (profile p.src s) r.encoded) (p.choose t).offset (shortScalar v)
  simp only [Single.report,valid,Option.map_some,Option.getD_some,nonce,msg,point,off,ch]
  exact (congrArg applyKeys h).trans (by simp only [applyKeys,weights,row])

end
end P521.Spec.Security.MuSig.AGM.Shared
