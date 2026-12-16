import OracleLoop

namespace P521.Spec

set_option exponentiation.threshold 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

-- The vector generator knows both secrets. It reduces the two sums
-- before multiplying by G.
private theorem combined_scalar (a b u v c w d f e : Nat) :
    let k := ((a+b)%n + c*((u+v)%n))%n
    let key := (w*d+f)%n
    let left := response ((a+c*u)%n) e (w*d%n)
    let right := response ((b+c*v)%n) e f
    (left+right)%n = response k e key := by
  intro k key left right
  have eq : ((left+right : Nat) : ZMod n) = ((k + e * key : Nat) : ZMod n) := by
    unfold left right response k key
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod]
    ring
  simpa only [ZMod.val_natCast,response] using congrArg ZMod.val eq

-- The oracle emits six records and has no rejection branch. The
-- claim concerns its aggregate and combined records when both scalar
-- sums are nonzero. It applies to either nonce generation mode.
theorem pair_signature (s : Profile) (d f : Nat) (m seedA seedB : Bytes)
    (preprocess : Bool) :
  let a := pack (base d)
  let b := pack (base f)
  let l := derive s 64 "musig/list" [a ++ b]
  let w := hash s "musig/weight" [l,a]
  let key := (w*d+f)%n
  let q := base key
  let pk := pack q
  let nonce := fun (i : String) (seed : Bytes) (x : Nat) (pub : Bytes) =>
    if preprocess then hash s ("musig/pre/nonce" ++ i) [seed,be 66 x,pub,l,pk]
    else hash s ("musig/nonce" ++ i) [seed,be 66 x,pub,l,pk,m]
  let a1 := nonce "1" seedA d a
  let a2 := nonce "2" seedA d a
  let b1 := nonce "1" seedB f b
  let b2 := nonce "2" seedB f b
  let u := (a1+b1)%n
  let v := (a2+b2)%n
  let c := hash s "musig/binding" [pack (base u),pack (base v),pk,m]
  let k := (u+c*v)%n
  let records := musigPair s d f m seedA seedB preprocess
  key ≠ 0 → k ≠ 0 →
    records[0]? = some ("aggregate",pk) ∧
    ∃ r z : Bytes, r.size = 66 ∧ z.size = 66 ∧
      records[5]? = some ("combined",r ++ z) ∧ Triple.accepts s pk m r z := by
  intro a b l w key q pk nonce a1 a2 b1 b2 u v c k records hd hk
  let r := base k
  let rx := pack r
  let e := hash s "schnorr/challenge" [rx,pk,m]
  let share := fun (x y t : Nat) =>
    response ((x+c*y)%n) e t
  let total := (share a1 a2 (w*d%n) + share b1 b2 f)%n
  refine ⟨rfl,rx,be 66 total,by simp [rx,pack,be],by simp [be],rfl,?_⟩
  have eq : total = response k e key :=
    combined_scalar a1 b1 a2 b2 c w d f e
  rw [eq]
  exact Triple.response_accepted s pk m rx key k
    (Nat.mod_lt _ prime_n.pos) hd (Nat.mod_lt _ prime_n.pos) hk
    (oracle_packed _ (Nat.mod_lt _ prime_n.pos) hd) (oracle_packed _ (Nat.mod_lt _ prime_n.pos) hk)

end P521.Spec

open Lean Elab Command in
run_cmd do
  let deps ← liftCoreM (collectAxioms ``P521.Spec.pair_signature)
  let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "Unexpected pair oracle axioms {extra}"
