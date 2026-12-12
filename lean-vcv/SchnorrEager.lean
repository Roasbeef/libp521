import SchnorrTypedAdapter

/-!
An eager variant of the typed wrapper. A cache miss for a signing
request also completes the raw-byte view of the fresh signature's
challenge point. This includes the reserved identity branch, whose
returned signature is always failure. It gives a simple relation
between the boundary states of the typed and prefix games.
-/
namespace P521.Spec.SchnorrAdapter

open OracleComp OracleSpec SchnorrRoute SchnorrCurve

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

local instance : SampleableType Scalar := SampleableType.ofFintype _

def runSignEager (id : String) (pk : XOnly) (tail : Nat) (ask : WireSign) :
    StateT (State tail) (OracleComp TypedWorld) (Option Bytes) := fun s => do
  let (mask,s') ← (readAux id pk tail ask.1).run s
  let tag : SignKey := (mask,pk.val,ask.2)
  let next := recordSign s' ask mask
  match s'.signed tag with
  | some answer => return (answer,next)
  | none => do
    let r ← typedSign ask.2.val
    let addr := encodeCell id pk (.inr (ask.2,r.1))
    let (_,s'') ← (fillRaw id pk tail addr).run next
    let answer := pack r
    return (answer,{s'' with signed := s''.signed.cacheQuery tag answer})

def eagerImpl (id : String) (pk : XOnly) (tail : Nat) :
    QueryImpl (Wire tail) (StateT (State tail) (OracleComp TypedWorld)) where
  toFun
  | .inr ask => runSignEager id pk tail ask
  | .inl q => impl id pk tail (.inl q)

def eagerAdversary (id : String) (tail : Nat) (a : WireAdversary tail) :
    SignatureAlg.UnforgeableAdversary P521Signature where
  main p := match SchnorrCurve.encode p with
    | none => pure (#[],(none,0))
    | some pk => do
      let z ← (simulateQ (eagerImpl id pk tail) (a pk)).run (State.empty tail)
      return (z.1.1.val,(unpack z.1.2).getD (none,0))

def signCore (d : Scalar) (m : Bytes) :
    OracleComp (unifSpec + HashOracle) TypedSig := do
  let k ← liftM ($ᵗ Scalar : ProbComp Scalar)
  let r := SchnorrCurve.encode (k • generator)
  let c ← query (spec := unifSpec + HashOracle) (.inr (m,r))
  return round d k c

theorem fs_sign_core (d : Scalar) (m : Bytes) :
    P521Signature.sign (normal (d • generator)) (orient (flip (d • generator)) d) m =
      signCore d m := by
  simp only [FiatShamir, P521.NormalizedSchnorr.sigma, signCore, round,
    liftM_bind, liftM_pure, bind_assoc, pure_bind, codec]
  have routeHash (r : Option XOnly) :
      (HasQuery.query (spec := HashOracle) (m,r) : OracleComp (unifSpec + HashOracle) Scalar) =
        query (spec := unifSpec + HashOracle) (.inr (m,r)) := rfl
  simp only [routeHash, P521.NormalizedSchnorr.orient, orient]
  rfl

-- The ideal adversary's final parser witnesses the correct challenge
-- coordinate and never rejects a valid byte forgery.
theorem eager_output_accepts (sp : Profile) (pk : XOnly) (m sig : Bytes)
    (accept : verify sp pk.val m sig = true) :
    let r := (unpack sig).getD (none,0)
    ∃ enc : XOnly, r.1 = some enc ∧
      rSigma.verify (point pk) r.1 (challenge sp pk.val m enc.val) r.2 = true := by
  obtain ⟨r,z,parsed,checked⟩ := unpack_verify sp pk m sig accept
  dsimp only
  rw [parsed]
  exact ⟨r,rfl,checked⟩

end
end P521.Spec.SchnorrAdapter
