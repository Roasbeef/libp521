import MuSigWide
import WideScalar
import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
A peer can ask for arbitrary bytes before choosing the roster.
Recover both packed points from the input and check the entire
framing before treating any byte string as a challenge address.
-/
namespace P521.Spec.Security.MuSig.Live.RawChallenge

open OracleComp OracleSpec SchnorrCurve FiatShamir AggregateFork
open SchnorrCurve.Short256 (E)
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

-- Keep the 32-byte challenge, the remaining 34 nonce bytes and the
-- optional suffix separate. A random draw of this product is uniform
-- over the entire bounded stream, even for a non-challenge address.
abbrev Rest (tail : Nat) := Fin (256^34) × Fin (256^tail)
abbrev Raw (tail : Nat) := E × Rest tail

def liftWithTail (tail : Nat) (e : E) : ProbComp (Raw tail) :=
  Prod.mk e <$> ($ᵗ Rest tail)

theorem liftWithTail_support (tail : Nat) (e : E) (v : Raw tail)
    (h : v ∈ support (liftWithTail tail e)) : v.1 = e := by
  obtain ⟨_,_,rfl⟩ := mem_support_map_peel _ _ h
  rfl

theorem liftRaw_factored (tail : Nat) :
    ($ᵗ Raw tail : ProbComp _) = (($ᵗ E : ProbComp _) >>= liftWithTail tail) := by
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_pure_comp]
  rfl

abbrev Cell := Bytes × PackedPoint × PackedPoint
abbrev Source (tail : Nat) := unifSpec + (Bytes →ₒ Raw tail)
abbrev Store (tail : Nat) := (Bytes →ₒ Raw tail).QueryCache

def tag (h : Cell) : Bytes × Commitment := (h.1,some h.2.1,some h.2.2)

def address (id : String) (h : Cell) : Bytes :=
  Security.query id 32 "schnorr/challenge" [h.2.2.val,h.2.1.val,h.1]

private def skip (b : Bytes) (n : Nat) := b.extract n b.size

private def guess (id : String) (x : Bytes) : Option Cell := do
  let rs := skip x ((SchnorrRoute.header id "schnorr/challenge" 32).size + 8)
  let r ← SchnorrAdapter.decode (rs.extract 0 66)
  let ks := skip rs (66 + 8)
  let k ← SchnorrAdapter.decode (ks.extract 0 66)
  return (skip ks (66 + 8),k,r)

def route (id : String) (x : Bytes) : Option Cell :=
  (guess id x).filter fun h => address id h == x

private theorem skip_left (a b : Bytes) : skip (a ++ b) a.size = b := by
  rw [skip,Array.size_append,Array.extract_append_right]
  simp

private theorem first (a : PackedPoint) (b : Bytes) :
    (a.val ++ b).extract 0 66 = a.val := by
  have cut (x : Bytes) (sz : x.size = 66) : (x ++ b).extract 0 66 = x := by
    rw [← sz,Array.extract_append_left]
    exact Array.extract_eq_self_of_le le_rfl
  exact cut _ a.property.1

private theorem skip_field (a : PackedPoint) (b c : Bytes) :
    skip (a.val ++ (be 8 b.size ++ c)) (66+8) = c := by
  have size : 66 + 8 = (a.val ++ be 8 b.size).size := by simp [be,a.property.1]
  rw [← Array.append_assoc,size,skip_left]

theorem route_address (id : String) (h : Cell) : route id (address id h) = some h := by
  rcases h with ⟨m,k,r⟩
  let top := SchnorrRoute.header id "schnorr/challenge" 32
  have enc : address id (m,k,r) =
      (top ++ be 8 r.val.size) ++ (r.val ++ (be 8 k.val.size ++
        (k.val ++ (be 8 m.size ++ m)))) := by
    simp [top,address,Security.query,derive,SchnorrRoute.header,frame,Array.append_assoc]
  have size : top.size + 8 = (top ++ be 8 r.val.size).size := by simp [be]
  have found : guess id (address id (m,k,r)) = some (m,k,r) := by
    rw [enc,guess,size,skip_left]
    simp only [first,skip_field,SchnorrAdapter.decode_ok,Option.bind_eq_bind,
      Option.bind_some,Option.pure_def]
  simp [route,found]

theorem route_sound {id : String} {x : Bytes} {h : Cell}
    (ok : route id x = some h) : address id h = x := by
  exact eq_of_beq (Option.filter_eq_some_iff.mp ok).2

theorem address_injective (id : String) : Function.Injective (address id) :=
  fun a b eq => Option.some.inj ((route_address id a).symm.trans (eq ▸ route_address id b))

variable {tail : Nat}

/-- On a cache miss, a canonical challenge gets one 256-bit draw from the
    managed oracle. Complete it to a byte string once, including the
    suffix beyond the 32 bytes used by the protocol. -/
def fill (id : String) (tail : Nat) (x : Bytes) : OracleComp World (Raw tail) :=
  match route id x with
  | none => liftComp ($ᵗ Raw tail : ProbComp _) World
  | some h => do
    let e ← OracleSpec.query (spec := World) (.inr (tag h))
    liftComp (liftWithTail tail e) World

def adapter (id : String) (tail : Nat) :
    QueryImpl (Source tail) (StateT (Store tail) (OracleComp World)) where
  toFun
  | .inl i => fun s => do
    let u ← OracleSpec.query (spec := World) (.inl i)
    return (u,s)
  | .inr x => fun s =>
    match s x with
    | some v => pure (v,s)
    | none => (fun v => (v,s.cacheQuery x v)) <$> fill id tail x

def onCell (id : String) (x : Bytes) := (route id x).isSome

def chargeRaw {tail : Nat} (on : Bytes → Bool) : (Source tail).Domain → Bool
  | .inl _ => false
  | .inr d => on d

abbrev charge (id : String) (tail : Nat) (t : (Source tail).Domain) :=
  chargeRaw (tail := tail) (onCell id) t = true

theorem adapter_cost (id : String) {α : Type} (p : OracleComp (Source tail) α)
    (q : Nat) (cost : p.IsQueryBoundP (charge id tail) q) (s : Store tail) :
    nmaHashQueryBound Bytes ((simulateQ (adapter id tail) p).run s) q := by
  unfold nmaHashQueryBound
  apply cost.simulateQ_run_StateT_of_step
  rintro (i|x) st
  · simp [adapter,StateT.run,charge,chargeRaw]
  · simp only [adapter,QueryImpl.mk_apply,StateT.run]
    cases hs : st x with
    | some v => simp
    | none =>
      rw [isQueryBoundP_map_iff]
      cases h : route id x with
      | none =>
        simp only [fill,h]
        exact (nmaHashQueryBound_liftComp_zero Bytes _).mono (Nat.zero_le _)
      | some cell =>
        simp only [fill,h,charge,chargeRaw,onCell,Option.isSome_some,ite_true]
        apply nmaHashQueryBound_bind Bytes (Q₁ := 1) (Q₂ := 0)
        · simp [nmaHashQueryBound]
        · intro e
          change nmaHashQueryBound Bytes (liftComp (liftWithTail tail e) World) 0
          generalize liftWithTail tail e = coins
          exact nmaHashQueryBound_liftComp_zero Bytes coins

/-- Every cached challenge is recoverable from the corresponding
    byte string, including when the first request came from a peer. -/
def Aligned (id : String) (s : Store tail) (t : Table) : Prop :=
  ∀ h, t.1 (tag h) = (s (address id h)).map (fun v => v.1)

theorem Aligned.other {id : String} {s : Store tail} {t : Table} (ok : Aligned id s t)
    {x : Bytes} (off : route id x = none) (v : Raw tail) :
    Aligned id (s.cacheQuery x v) t := by
  intro h
  have ne : address id h ≠ x := by
    rintro rfl
    rw [route_address] at off
    contradiction
  rw [QueryCache.cacheQuery_of_ne _ _ ne,ok]

theorem Aligned.put {id : String} {s : Store tail} {t : Table} (ok : Aligned id s t)
    (h : Cell) (e : E) (v : Raw tail) (eq : v.1 = e) :
    Aligned id (s.cacheQuery (address id h) v) (t.1.cacheQuery (tag h) e,t.2 ++ [tag h]) := by
  intro j
  by_cases same : j = h
  · subst j
    simp [eq]
  · have diff : tag j ≠ tag h := by
      intro equal
      simp [tag] at equal
      exact same (Prod.ext equal.1 (Prod.ext equal.2.1 equal.2.2))
    have ne : address id j ≠ address id h := fun eq => same (address_injective id eq)
    simp only [QueryCache.cacheQuery_of_ne _ _ diff,QueryCache.cacheQuery_of_ne _ _ ne]
    exact ok j

end
end P521.Spec.Security.MuSig.Live.RawChallenge
