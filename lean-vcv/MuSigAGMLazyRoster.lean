import MuSigAGMLazyBase

/-!
Roster construction and round preparation read the same byte oracle as
the caller. Each fixed stream recovers the draft, including failed
parses, zero weights and points at infinity.
-/
namespace P521.Spec.Security.MuSig.AGM.Lazy

open OracleComp OracleSpec Live.RawChallenge
open SchnorrRoute (Raw rawPrefix)
noncomputable section
set_option maxRecDepth 5000
set_option exponentiation.threshold 2048

variable {tail : Nat}

def readBytes (tail : Nat) (id : String) (width : Nat) (label : String) (parts : List Bytes) :
    OracleComp (Bytes →ₒ Raw tail) Bytes := do
  let raw ← (Bytes →ₒ Raw tail).query (Security.query id width label parts)
  return rawPrefix raw width

def readHash (tail : Nat) (id label : String) (parts : List Bytes) :
    OracleComp (Bytes →ₒ Raw tail) Nat :=
  (fun b => num b % 2^521 % n) <$> readBytes tail id 66 label parts

def readChallenge (tail : Nat) (id : String) (parts : List Bytes) :
    OracleComp (Bytes →ₒ Raw tail) Nat :=
  (fun b => num b % (2^256)) <$> readBytes tail id 32 "schnorr/challenge" parts

theorem readBytes_fixed (stream : Bytes → Raw tail) (id : String) (width : Nat)
    (label : String) (parts : List Bytes) :
    simulateQ (fixed stream) (readBytes tail id width label parts) =
      pure (derive (streamProfile id stream) width label parts) := by
  simp only [readBytes,simulateQ_bind,simulateQ_spec_query,fixed_query,pure_bind,simulateQ_pure]
  rfl

theorem readHash_fixed (stream : Bytes → Raw tail) (id label : String) (parts : List Bytes) :
    simulateQ (fixed stream) (readHash tail id label parts) =
      pure (hash (streamProfile id stream) label parts) := by
  rw [readHash,simulateQ_map,readBytes_fixed,map_pure]
  rfl

theorem readChallenge_fixed (stream : Bytes → Raw tail) (id : String) (parts : List Bytes) :
    simulateQ (fixed stream) (readChallenge tail id parts) =
      pure (shortChallenge (streamProfile id stream) parts) := by
  rw [readChallenge,simulateQ_map,readBytes_fixed,map_pure]
  rfl

/-- The second key has weight one without an oracle read. -/
private def weights (tail : Nat) (id : String) (digest : Bytes) (xs : List (Bytes × Nat)) :
    OracleComp (Bytes →ₒ Raw tail) (List Nat) :=
  xs.mapM fun (key,i) =>
    if i = 1 then pure 1 else readHash tail id "musig/weight" [digest,key]

private theorem weights_fixed (stream : Bytes → Raw tail) (id : String) (digest : Bytes)
    (xs : List (Bytes × Nat)) :
    simulateQ (fixed stream) (weights tail id digest xs) =
      pure (xs.map fun (key,i) =>
        if i = 1 then 1 else hash (streamProfile id stream) "musig/weight" [digest,key]) := by
  unfold weights
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨key,i⟩
    rw [List.mapM_cons,List.map_cons]
    by_cases h : i = 1 <;> simp [h,readHash_fixed,ih]

private def rosterQ (tail : Nat) (id : String) (keys : List Bytes) :
    OracleComp (Bytes →ₒ Raw tail) (Option Roster) := do
  if 2 ≤ keys.length ∧ keys.eraseDups = keys then
    let some points := keys.mapM unpack | return none
    let l ← readBytes tail id 64 "musig/list" [keys.foldl (· ++ ·) #[]]
    let ws ← weights tail id l keys.zipIdx
    return (do
      guard (!ws.contains 0)
      let q := plus (List.zipWith times ws points)
      guard (q.z ≠ 0)
      return ⟨keys,ws,l,pack q⟩ : Option Roster)
  else return none

private theorem roster_fixed (stream : Bytes → Raw tail) (id : String) (keys : List Bytes) :
    simulateQ (fixed stream) (rosterQ tail id keys) =
      pure (roster (streamProfile id stream) keys) := by
  unfold rosterQ roster
  split
  · rename_i h
    rw [guard,ite_eq_left h,pure_bind]
    cases keys.mapM unpack <;>
      simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_none,simulateQ_bind,
        readBytes_fixed,weights_fixed,pure_bind,simulateQ_pure]
  · rename_i h
    simp [guard,h]

def build (tail : Nat) (id : String) (ctx : Reservations.Context) :
    OracleComp (Bytes →ₒ Raw tail) (Option Roster) := do
  let result ← rosterQ tail id ctx.keys
  return (do
    let g ← result
    let (adjusted,_) ← applyTweaks g ctx.tweaks
    return adjusted : Option Roster)

theorem build_fixed (stream : Bytes → Raw tail) (id : String) (ctx : Reservations.Context) :
    simulateQ (fixed stream) (build tail id ctx) =
      pure (Reservations.build (streamProfile id stream) ctx) := by
  rw [build,simulateQ_bind,roster_fixed,pure_bind,simulateQ_pure]
  rfl

private def decodePair (pair : Bytes) : Option (J × J) := do
  guard (pair.size = 132)
  return (← unpack (pair.extract 0 66), ← unpack (pair.extract 66 132))

def prepare (tail : Nat) (id : String) (group : Roster) (msg : Bytes) (ps : List Bytes) :
    OracleComp (Bytes →ₒ Raw tail) (Option Round) := do
  if ps.length = group.keys.length ∧ ps.eraseDups = ps then
    let some pairs := ps.mapM decodePair | return none
    let u := plus (pairs.map Prod.fst)
    let v := plus (pairs.map Prod.snd)
    if u.z ≠ 0 ∧ v.z ≠ 0 then
      let b ← readHash tail id "musig/binding" [pack u,pack v,group.pk,msg]
      let t := plus [u,times b v]
      if t.z ≠ 0 then
        let e ← readChallenge tail id [pack t,group.pk,msg]
        return some ⟨pairs,b,t,e⟩
      else return none
    else return none
  else return none

theorem prepare_fixed (stream : Bytes → Raw tail) (id : String) (group : Roster) (msg : Bytes)
    (ps : List Bytes) :
    simulateQ (fixed stream) (prepare tail id group msg ps) =
      pure (P521.Spec.prepare (streamProfile id stream) group msg ps) := by
  unfold prepare P521.Spec.prepare
  split
  · rename_i h
    rw [guard,ite_eq_left h,pure_bind]
    cases parsed : ps.mapM decodePair with
    | none =>
      unfold decodePair at parsed
      rw [parsed,simulateQ_pure]
      rfl
    | some pairs =>
      unfold decodePair at parsed
      rw [parsed,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      split
      · rename_i finite
        rw [guard,ite_eq_left finite,pure_bind,simulateQ_bind,readHash_fixed,pure_bind]
        split
        · rename_i ok
          rw [guard,ite_eq_left ok,pure_bind,simulateQ_bind,readChallenge_fixed,pure_bind,simulateQ_pure]
          rfl
        · rename_i bad
          rw [guard,ite_eq_right bad,simulateQ_pure]
          rfl
      · rename_i bad
        rw [guard,ite_eq_right bad,simulateQ_pure]
        rfl
  · rename_i bad
    simp [guard,bad]

end
end P521.Spec.Security.MuSig.AGM.Lazy
