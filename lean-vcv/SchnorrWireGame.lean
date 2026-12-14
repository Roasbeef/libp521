import SchnorrTypedAdapter
import SchnorrPrefixNonce

/-! The byte-level Schnorr signer as an oracle program. It reads the
framed aux, masked-nonce, and challenge cells from the same bounded
XOF. The public byte adversary gets raw prefixes of the very same
addresses. The tables' sampler is supplied separately. -/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrRoute SchnorrCurve Security
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

def profile (id : String) {tail : Nat} (stream : Bytes → Raw tail) : Profile :=
  ⟨id,fun input width => rawPrefix (stream input) width⟩

def request (d : Scalar) (ask : WireSign) : Security.Nonce.Request :=
  ⟨be 66 d.val,ask.2.val,ask.1.val⟩

def nonceAddr (id : String) (d : Scalar) (ask : WireSign) (mask : Bytes) : Bytes :=
  (request d ask).address ⟨id,fun _ _ => mask⟩

theorem nonceAddr_actual {tail : Nat} (id : String) (stream : Bytes → Raw tail)
    (d : Scalar) (ask : WireSign) :
    nonceAddr id d ask ((request d ask).mask (profile id stream)) =
      (request d ask).address (profile id stream) := rfl

def maskDraw (x : ChallengeDraw) : Bytes := (be 66 x.val).extract 0 66

def askCell {tail : Nat} (c : Cell) : OracleComp (Frontend tail) ChallengeDraw :=
  query (spec := Frontend tail) (.inl (.inr (.inl c)))

def askPrivate {tail : Nat} (raw : Bytes) : OracleComp (Frontend tail) (Raw tail) :=
  query (spec := Frontend tail) (.inr raw)

def signBody (id : String) (tail : Nat) (d : Scalar) (ask : WireSign) :
    OracleComp (Frontend tail) (Option Bytes) := do
  let ax ← askCell (tail := tail) (.inl ask.1)
  let nx ← askPrivate (tail := tail) (nonceAddr id d ask (maskDraw ax))
  let k := reducedChallenge nx.1
  let r := SchnorrCurve.encode (k • generator)
  let c ← askCell (tail := tail) (.inr (ask.2,r))
  return pack (round d k (reducedChallenge c))

-- Fixed tables let us check the executable wire algorithm, independent
-- of how that table is later sampled. The extra query at the ideal-zero
-- address has no effect on the return value for a zero nonce.
def fixedWorld (id : String) (pk : PackedPoint) {tail : Nat} (stream : Bytes → Raw tail) :
    QueryImpl (Frontend tail) ProbComp where
  toFun
  | .inl (.inl i) => query (spec := unifSpec) i
  | .inl (.inr (.inl c)) => pure (stream (encodeCell id pk c)).1
  | .inl (.inr (.inr raw)) => pure (stream raw)
  | .inr raw => pure (stream raw)

theorem request_valid (d : Scalar) (hd : d ≠ 0) (ask : WireSign) :
    (request d ask).valid := by
  have ds : num (be 66 d.val) = d.val :=
    Triple.num_be _ _ (d.val_lt.trans (by decide))
  have dn : 0 < d.val := Nat.pos_of_ne_zero fun h => hd (ZMod.val_injective _ (by simpa using h))
  have w : (be 66 d.val).size = 66 := by simp [be]
  simp only [request, Security.Nonce.Request.valid, Security.Nonce.Request.pk, publicX, ds, dn,
    d.val_lt, w, ask.1.property, guard_true, Option.pure_def, eq_self, and_self]
  exact ⟨rfl,trivial⟩

private theorem fixed_sampled (id : String) {tail : Nat} (stream : Bytes → Raw tail)
    (req : Security.Nonce.Request) (valid : req.valid) :
    let sp := profile id stream
    let addr := req.address sp
    signChecked sp req.sk req.m req.aux = Security.Nonce.sampled sp req (stream addr).1 := by
  intro sp addr
  let t : Bytes → Option ChallengeDraw := fun q => if q = addr then some (stream addr).1 else none
  have belongs : Security.Nonce.IsNonceTable sp t := by
    intro q h
    by_cases e : q = addr
    · exact ⟨req.fields sp,e⟩
    · exact False.elim (h (by simp [t,e]))
  have same : Security.Nonce.cached sp t = sp := by
    unfold Security.Nonce.cached
    congr 1
    funext q w
    by_cases h : q = addr
    · subst q
      by_cases w' : w = 66
      · subst w; simp [t,scalarPrefix]
      · simp [t,w']
        rfl
    · simp only [t, h, ite_false]
      rfl
  have ht : t (req.address sp) = some (stream addr).1 := by change t addr = _; simp [t]
  have solved := Security.Nonce.sign_cached valid belongs ht
  rw [same] at solved
  exact solved

theorem signBody_wire (id : String) (pk : PackedPoint) {tail : Nat} (stream : Bytes → Raw tail)
    (d : Scalar) (hd : d ≠ 0) (key : SchnorrCurve.encode (d • generator) = some pk)
    (ask : WireSign) :
    simulateQ (fixedWorld id pk stream) (signBody id tail d ask) =
      pure (signChecked (profile id stream) (be 66 d.val) ask.2.val ask.1.val) := by
  let req := request d ask
  let sp := profile id stream
  let out := stream (req.address sp)
  have aux : req.mask sp = maskDraw (stream (encodeCell id pk (.inl ask.1))).1 := by
    rw [Security.Nonce.Request.mask,derive_eq]
    exact prefix66 _
  have priv : nonceAddr id d ask (maskDraw (stream (encodeCell id pk (.inl ask.1))).1) =
      req.address sp := by
    rw [← aux]
    exact nonceAddr_actual id stream d ask
  have sample := fixed_sampled id stream req (request_valid d hd ask)
  have packed := round_sampled sp req out.1 d hd rfl
  simp only [signBody,simulateQ_bind,askCell,askPrivate,HasQuery.query,simulateQ_spec_query,fixedWorld,
    simulateQ_pure,pure_bind,priv]
  rw [show stream (req.address sp) = out from rfl]
  change _ = pure (signChecked sp req.sk req.m req.aux)
  rw [sample, packed]
  generalize heq : reducedChallenge out.1 = k
  by_cases hk : k = 0
  · rw [hk,pack_round_zero,pack_round_zero]
  · have bp : pk.val = Spec.pack (base d.val) := by
      have rhs := (encode_bytes (d • generator)).trans (generator_raw d hd)
      simpa only [key,Option.map_some,Option.some.injEq] using rhs
    have br := (encode_bytes (k • generator)).trans (generator_raw k hk)
    cases hr : SchnorrCurve.encode (k • generator) with
    | none => simp [hr] at br
    | some r =>
      have rv : r.val = Spec.pack (base k.val) := by
        simpa only [hr,Option.map_some,Option.some.injEq] using br
      have hash_eq : reducedChallenge (stream (encodeCell id pk (.inr (ask.2,some r)))).1 =
          challenge sp (Spec.pack (base d.val)) req.m (Spec.pack (base k.val)) := by
        rw [← bp,← rv]
        change ((num (be 66 _)%n : Nat) : Scalar) =
          ((hash sp "schnorr/challenge" [r.val,pk.val,ask.2.val] : Nat) : Scalar)
        unfold hash
        rw [derive_eq]
        change _ = ((num (rawPrefix (stream (encodeCell id pk (.inr (ask.2,some r)))) 66)%n : Nat) : Scalar)
        rw [scalarPrefix]
      rw [hash_eq]

def handleBody (id : String) (tail : Nat) (d : Scalar)
    (_pk : PackedPoint) : QueryImpl (Wire tail) (StateT (State tail) (OracleComp (Frontend tail))) where
  toFun
  | .inl (.inl i) => liftM (query (spec := Frontend tail) (.inl (.inl i)) :
        OracleComp (Frontend tail) (Fin (i+1)))
  | .inl (.inr (raw,w)) => fun s => do
    let x ← query (spec := Frontend tail) (.inl (.inr (.inr raw)))
    return (rawPrefix x w.val,{s with rawLog := raw :: s.rawLog})
  | .inr ask => fun s => do
    let ans ← signBody id tail d ask
    return (ans,{s with seen := ask.2 :: s.seen, auxLog := s.auxLog})
 
end
end P521.Spec.SchnorrAdapter
