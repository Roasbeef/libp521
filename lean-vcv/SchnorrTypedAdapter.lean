import ChallengePrefix
import P521Schnorr
import SchnorrUniform

/-!
A public-key-only wrapper translating a bounded-prefix byte adversary
into an adversary for the v4.36 VCVio P-521 scheme. Its two caches are
separate: the raw cache remembers the whole reply, and the signing
cache remembers the first typed response for a public mask/key/message.
A zero-nonce response maps to failure and the failure is cached too.
-/
namespace P521.Spec.SchnorrAdapter

open SchnorrCurve.Short256

open OracleComp OracleSpec
open SchnorrCurve SchnorrRoute Security
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

abbrev WireSign := Aux × Msg
abbrev WireProbe (tail : Nat) := Bytes × Fin (66+tail+1)
abbrev Wire (tail : Nat) := (unifSpec + (WireProbe tail →ₒ Bytes)) + (WireSign →ₒ Option Bytes)
abbrev TypedSig := Option PackedPoint × Scalar
abbrev HashOracle := (Bytes × Option PackedPoint) →ₒ E
abbrev TypedWorld := (unifSpec + HashOracle) + (Bytes →ₒ TypedSig)
abbrev SignKey := Bytes × Bytes × Msg
abbrev SignCache := (SignKey →ₒ Option Bytes).QueryCache
abbrev RawCache (tail : Nat) := (Bytes →ₒ Raw tail).QueryCache

def pack (sig : TypedSig) : Option Bytes :=
  sig.1.map fun r => r.val ++ be 66 sig.2.val

abbrev decode := decodePoint

theorem decode_ok (r : PackedPoint) : decode r.val = some r := decodePoint_ok r

theorem decode_bytes {b : Bytes} {r : PackedPoint} (code : decode b = some r) : r.val = b := by
  unfold decode decodePoint at code
  split at code
  · contradiction
  · exact congrArg Subtype.val (Option.some.inj code).symm

def unpack (sig : Bytes) : Option TypedSig := do
  guard (sig.size = 132)
  let r ← decode (sig.extract 0 66)
  let z := num (sig.extract 66 132)
  guard (z < n)
  return (some r, (z : Scalar))

theorem unpack_pack (r : PackedPoint) (z : Scalar) :
    unpack (r.val ++ be 66 z.val) = some (some r,z) := by
  have hr : r.val.size = 66 := r.property.1
  have hz : (be 66 z.val).size = 66 := by simp [be]
  have split (a b : Bytes) (ha : a.size = 66) (hb : b.size = 66) :
      (a ++ b).size = 132 ∧ (a ++ b).extract 0 66 = a ∧ (a ++ b).extract 66 132 = b := by
    refine ⟨by simp [ha,hb], ?_,?_⟩
    · rw [← ha,Array.extract_append_left]; simp
    · rw [show 132 = a.size+b.size by omega, ← ha, Array.extract_append_right]; simp
  obtain ⟨h,l,rr⟩ := split _ _ hr hz
  have val := Triple.num_be 66 z.val (z.val_lt.trans (by decide : n < 256^66))
  simp only [unpack,h,l,rr,decode_ok,guard_true,pure_bind, val, z.val_lt, ZMod.natCast_zmod_val]
  rfl

theorem unpack_verify (sp : Profile) (pk : PackedPoint) (m sig : Bytes)
    (accept : verify sp pk.val m sig = true) :
    ∃ r z, unpack sig = some (some r,z) ∧
      rSigma.verify (point pk) (some r) (challenge sp pk.val m r.val) z = true := by
  have size : sig.size = 132 := by
    by_contra h
    simp [verify, equation, guard, h] at accept
  let r := sig.extract 0 66
  let z := sig.extract 66 132
  have hr : r.size = 66 := by simp [r,size]
  have hs : z.size = 66 := by simp [z,size]
  have split : sig = r ++ z := by
    dsimp only [r,z]
    rw [Array.extract_append_extract]
    exact (Array.extract_eq_self_of_le (ge_of_eq size.symm)).symm
  obtain ⟨key,rc,sc,e1,e2,e3,rel⟩ := (verify_parsed sp _ m r z pk.property.1 hr hs).mp
    (by simpa only [← split] using accept)
  have eq : key = pk := Subtype.ext e1
  subst key
  refine ⟨rc,sc,?_ ,?_⟩
  · rw [split,← e2,e3,unpack_pack]
  · rw [← wire_valid sp pk rc m sc]
    rwa [split,← e2,e3] at accept

theorem unpack_exact (sig : Bytes) (y : TypedSig) (h : unpack sig = some y) :
    pack y = some sig ∧ y.1.isSome = true := by
  unfold unpack at h
  by_cases hs : sig.size = 132
  · simp only [hs,guard_true,pure_bind] at h
    cases code : decode (sig.extract 0 66) with
    | none => rw [code] at h; contradiction
    | some r =>
      let raw := sig.extract 66 132
      by_cases hz : num raw < n
      · have proofWidth : raw.size = 66 := by simp [raw,hs]
        have rc := decode_bytes code
        change num (sig.extract 66 132) < n at hz
        simp only [code,Option.bind_eq_bind,Option.bind_some,hz,guard,ite_true,Option.pure_def] at h
        have e := Option.some.inj h
        subst y
        simp only [pack,Option.map_some,Option.isSome_some,and_true,Option.some.injEq,
          ZMod.val_natCast, Nat.mod_eq_of_lt hz]
        have concat : (sig.extract 0 66) ++ raw = sig := by
          dsimp only [raw]
          rw [Array.extract_append_extract]
          exact Array.extract_eq_self_of_le (ge_of_eq hs.symm)
        have beRaw : be 66 (num raw) = raw := by
          simpa only [proofWidth] using Triple.be_num raw
        rw [rc,beRaw,concat]
      · change ¬num (sig.extract 66 132) < n at hz
        simp [code,guard,hz] at h
  · simp [guard,hs] at h

def typedSign (m : Bytes) : OracleComp TypedWorld TypedSig :=
  query (spec := TypedWorld) (.inr m)

def typedHash (m : Bytes) (r : Option PackedPoint) : OracleComp TypedWorld E :=
  query (spec := TypedWorld) (.inl (.inr (m,r)))

structure State (tail : Nat) where
  raw : RawCache tail
  signed : SignCache
  seen : List Msg
  auxLog : List (Aux × Bytes)
  rawLog : List Bytes

def State.empty (tail : Nat) : State tail := ⟨∅,∅,[],[],[]⟩

/-- Raw fill happens only on the first touch of an address. For a routed
challenge the completion is a preimage of the *typed* scalar answer, not
a new scalar draw. The tail used for longer probes is independent. -/
def drawPrefix (id : String) (pk : PackedPoint) (x : Bytes) :
    OracleComp TypedWorld ChallengeDraw :=
  match route id pk x with
  | some (.inr (m,r)) => typedHash m.val r >>= fun c => liftComp (complete32 c) TypedWorld
  | _ => liftComp ($ᵗ ChallengeDraw : ProbComp ChallengeDraw) TypedWorld

def rawDraw (id : String) (pk : PackedPoint) (tail : Nat) (x : Bytes) :
    OracleComp TypedWorld (Raw tail) :=
  drawPrefix id pk x >>= fun u =>
    (fun rest => (u,rest)) <$> liftComp ($ᵗ Fin (256^tail) : ProbComp _) TypedWorld

def fillRaw (id : String) (pk : PackedPoint) (tail : Nat) (x : Bytes) :
    StateT (State tail) (OracleComp TypedWorld) (Raw tail) := fun s =>
  match s.raw x with
  | some y => pure (y,s)
  | none => do
    let y ← rawDraw id pk tail x
    return (y,{ s with raw := s.raw.cacheQuery x y })

def readAux (id : String) (pk : PackedPoint) (tail : Nat) (a : Aux) :
    StateT (State tail) (OracleComp TypedWorld) Bytes :=
  (fun z => rawPrefix z 66) <$> fillRaw id pk tail (encodeCell id pk (.inl a))

def recordSign {tail : Nat} (s : State tail) (ask : WireSign) (mask : Bytes) : State tail :=
  {s with seen := ask.2 :: s.seen, auxLog := (ask.1,mask) :: s.auxLog}

def runSign (id : String) (pk : PackedPoint) (tail : Nat) (ask : WireSign) :
    StateT (State tail) (OracleComp TypedWorld) (Option Bytes) := fun s => do
  let (mask,s') ← (readAux id pk tail ask.1).run s
  let tag : SignKey := (mask,pk.val,ask.2)
  let next := recordSign s' ask mask
  match s'.signed tag with
  | some answer => return (answer,next)
  | none =>
    let answer := pack (← typedSign ask.2.val)
    return (answer,{next with signed := s'.signed.cacheQuery tag answer})

def runRaw (id : String) (pk : PackedPoint) (tail : Nat) (ask : WireProbe tail) :
    StateT (State tail) (OracleComp TypedWorld) Bytes := fun s => do
  let (value,s') ← (fillRaw id pk tail ask.1).run s
  return (rawPrefix value ask.2.val,{s' with rawLog := ask.1 :: s'.rawLog})

def impl (id : String) (pk : PackedPoint) (tail : Nat) :
    QueryImpl (Wire tail) (StateT (State tail) (OracleComp TypedWorld)) where
  toFun
  | .inl (.inl i) => liftM (query (spec := TypedWorld) (.inl (.inl i)) : OracleComp TypedWorld (Fin (i+1)))
  | .inl (.inr r) => runRaw id pk tail r
  | .inr s => runSign id pk tail s

theorem fillRaw_hit (id : String) (pk : PackedPoint) (tail : Nat) (x : Bytes)
    (s : State tail) (value : Raw tail) (h : s.raw x = some value) :
    (fillRaw id pk tail x).run s = pure (value,s) := by
  change (match s.raw x with | some y => pure (y,s) | none => _) = _
  rw [h]

theorem rawDraw_aux (id : String) (pk : PackedPoint) (tail : Nat) (a : Aux) :
    rawDraw id pk tail (encodeCell id pk (.inl a)) = (do
      let u ← liftComp ($ᵗ ChallengeDraw : ProbComp ChallengeDraw) TypedWorld
      let rest ← liftComp ($ᵗ Fin (256^tail) : ProbComp _) TypedWorld
      return (u,rest)) := by
  simp [rawDraw,drawPrefix,route_encode,bind_pure_comp]

theorem rawDraw_challenge (id : String) (pk : PackedPoint) (tail : Nat) (h : Hash) :
    rawDraw id pk tail (encodeCell id pk (.inr h)) = (do
      let c ← typedHash h.1.val h.2
      let u ← liftComp (complete32 c) TypedWorld
      let rest ← liftComp ($ᵗ Fin (256^tail) : ProbComp _) TypedWorld
      return (u,rest)) := by
  simp [rawDraw,drawPrefix,route_encode,bind_assoc,bind_pure_comp]

private theorem readAux_hit (id : String) (pk : PackedPoint) (tail : Nat) (a : Aux)
    (s : State tail) (value : Raw tail)
    (seen : s.raw (encodeCell id pk (.inl a)) = some value) :
    readAux id pk tail a s = pure (rawPrefix value 66,s) := by
  change (readAux id pk tail a).run s = _
  rw [readAux,StateT.run_map,fillRaw_hit _ _ _ _ _ _ seen,map_pure]

theorem runSign_hit (id : String) (pk : PackedPoint) (tail : Nat) (ask : WireSign)
    (s : State tail) (value : Raw tail) (answer : Option Bytes)
    (seenMask : s.raw (encodeCell id pk (.inl ask.1)) = some value)
    (seenSign : s.signed (rawPrefix value 66,pk.val,ask.2) = some answer) :
    (runSign id pk tail ask).run s = pure (answer,recordSign s ask (rawPrefix value 66)) := by
  simp only [runSign,StateT.run,readAux_hit _ _ _ _ _ _ seenMask,pure_bind,seenSign]

theorem runSign_miss (id : String) (pk : PackedPoint) (tail : Nat) (ask : WireSign)
    (s : State tail) (value : Raw tail)
    (seenMask : s.raw (encodeCell id pk (.inl ask.1)) = some value)
    (newSign : s.signed (rawPrefix value 66,pk.val,ask.2) = none) :
    (runSign id pk tail ask).run s = (do
      let response ← typedSign ask.2.val
      let next := recordSign s ask (rawPrefix value 66)
      let c := s.signed.cacheQuery (rawPrefix value 66,pk.val,ask.2) (pack response)
      return (pack response,{next with signed := c})) := by
  simp only [runSign,StateT.run,readAux_hit _ _ _ _ _ _ seenMask,pure_bind,newSign]

def round (d k : Scalar) (e : E) : TypedSig :=
  (SchnorrCurve.encode (k • generator), k + embed e * d)

theorem pack_round_zero (d : Scalar) (e : E) : pack (round d 0 e) = none := by
  rfl

/-- This is exactly the bytes from the specification once the
wide nonce and short challenge have been supplied. In particular the
zero branch does not produce a serializable signature. -/
theorem round_sampled (sp : Profile) (s : Security.Nonce.Request)
    (x : ChallengeDraw) (d : Scalar) (dne : d ≠ 0)
    (key : s.sk = be 66 d.val) :
    let k := reducedChallenge x
    let pk := Spec.pack (base d.val)
    let rx := Spec.pack (base k.val)
    Security.Nonce.sampled sp s x = pack (round d k ⟨shortChallenge sp [rx,pk,s.m],shortChallenge_lt sp _⟩) := by
  dsimp only
  rw [reducedChallenge_eq]
  rw [sampled_response sp s x d dne key]
  let k : Scalar := x.val
  change (if k = 0 then _ else _) = pack (round d k _)
  by_cases zero : k = 0
  · rw [ite_eq_left zero,zero,pack_round_zero]
  · rw [ite_eq_right zero]
    have encoded := (encode_bytes (k • generator)).trans (generator_raw k zero)
    cases h : SchnorrCurve.encode (k • generator) with
    | none => simp [h] at encoded
    | some r =>
      have eq : r.val = Spec.pack (base k.val) := by simpa only [h, Option.map_some, Option.some.injEq] using encoded
      change _ = pack (SchnorrCurve.encode (k • generator), _)
      rw [h]
      exact congrArg (fun b => some (b ++ _)) eq.symm

abbrev WireAdversary (tail : Nat) := PackedPoint → OracleComp (Wire tail) (Msg × Bytes)
abbrev P521Signature := FiatShamir.inROM proto keyGen Bytes

def adversary (id : String) (tail : Nat) (a : WireAdversary tail) :
    SignatureAlg.UnforgeableAdversary P521Signature where
  main p := match SchnorrCurve.encode p with
    | none => pure (#[],(none,0))
    | some pk => do
      let ((msg,sig),_) ← (simulateQ (impl id pk tail) (a pk)).run (State.empty tail)
      return (msg.val,(unpack sig).getD (none,0))

end
end P521.Spec.SchnorrAdapter
