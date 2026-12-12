import OracleLoop

namespace P521.Spec

set_option exponentiation.threshold 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

-- The vector generator knows both secrets. It reduces the two sums
-- before multiplying by G and adjusts the two shares separately.
private theorem sign_cast (a y : Nat) (small : a < n) :
    (signed a y : ZMod n) = if y%2 = 0 then (a : ZMod n) else -(a : ZMod n) := by
  unfold signed
  split
  · rfl
  rw [ZMod.natCast_mod,Nat.cast_sub small.le,ZMod.natCast_self,zero_sub]

private theorem combined_scalar (a b u v c w d f e y z : Nat) (small : f < n) :
    let k := ((a+b)%n + c*((u+v)%n))%n
    let key := (w*d+f)%n
    let left := response (signed ((a+c*u)%n) z) e (signed (w*d%n) y)
    let right := response (signed ((b+c*v)%n) z) e (signed f y)
    (left+right)%n = response (signed k z) e (signed key y) := by
  intro k key left right
  have reduced (t : Nat) : t%n < n := Nat.mod_lt _ prime_n.pos
  have eq : ((left+right : Nat) : ZMod n) =
      ((signed k z + e * signed key y : Nat) : ZMod n) := by
    unfold left right response k key
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,sign_cast _ _ (reduced _),
      sign_cast f _ small]
    split <;> split <;> ring
  simpa only [ZMod.val_natCast,response] using congrArg ZMod.val eq

-- The oracle emits six records and has no rejection branch. The
-- claim concerns its aggregate and combined records when both scalar
-- sums are nonzero. It applies to either nonce generation mode.
theorem pair_signature (s : Profile) (d f : Nat) (m seedA seedB : Bytes)
    (preprocess : Bool) (small : f < n) :
  let a := compressed d
  let b := compressed f
  let l := derive s 64 "musig/list" [a ++ b]
  let w := hash s "musig/weight" [l,a]
  let key := (w*d+f)%n
  let q := base key
  let pk := be 66 q.x
  let nonce := fun (i : String) (seed : Bytes) (x : Nat) (pub : Bytes) =>
    if preprocess then hash s ("musig/pre/nonce" ++ i) [seed,be 66 x,pub,l,pk]
    else hash s ("musig/nonce" ++ i) [seed,be 66 x,pub,l,pk,m]
  let a1 := nonce "1" seedA d a
  let a2 := nonce "2" seedA d a
  let b1 := nonce "1" seedB f b
  let b2 := nonce "2" seedB f b
  let u := (a1+b1)%n
  let v := (a2+b2)%n
  let c := hash s "musig/binding" [compressed u,compressed v,pk,m]
  let k := (u+c*v)%n
  let records := musigPair s d f m seedA seedB preprocess
  key ≠ 0 → k ≠ 0 →
    records[0]? = some ("aggregate",pk) ∧
    ∃ r z : Bytes, r.size = 66 ∧ z.size = 66 ∧
      records[5]? = some ("combined",r ++ z) ∧ Triple.accepts s pk m r z := by
  intro a b l w key q pk nonce a1 a2 b1 b2 u v c k records hd hk
  let r := base k
  let rx := be 66 r.x
  let e := hash s "schnorr/challenge" [rx,pk,m]
  let share := fun (x y t : Nat) =>
    response (signed ((x+c*y)%n) r.y) e (signed t q.y)
  let total := (share a1 a2 (w*d%n) + share b1 b2 f)%n
  refine ⟨rfl,rx,be 66 total,by simp [rx,be],by simp [be],rfl,?_⟩
  have eq : total = response (signed k r.y) e (signed key q.y) :=
    combined_scalar a1 b1 a2 b2 c w d f e q.y r.y small
  rw [eq]
  exact Triple.response_accepted s pk m rx key (signed key q.y) k (signed k r.y)
    (Nat.mod_lt _ prime_n.pos) hd (Nat.mod_lt _ prime_n.pos) hk
    (oracle_even _ (Nat.mod_lt _ prime_n.pos) hd) (oracle_even _ (Nat.mod_lt _ prime_n.pos) hk)

end P521.Spec

open Lean Elab Command in
run_cmd do
  let deps ← liftCoreM (collectAxioms ``P521.Spec.pair_signature)
  let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "Unexpected pair oracle axioms {extra}"
