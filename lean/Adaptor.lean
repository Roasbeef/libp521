import Drafts

namespace P521.Spec

def negate (q : J) : J := ⟨q.x, sub 0 q.y, q.z⟩

def adaptorNonce (s : Profile) (d : Nat) (pk tp m aux : Bytes) :=
  let masked := (be 66 d).zipWith (· ^^^ ·) (derive s 66 "schnorr/aux" [aux])
  hash s "schnorr/adaptor/nonce" [masked,pk,tp,m]

-- The signature parser and challenge are shared with Schnorr. A
-- pre-signature must recover the finite difference R - T.
def preVerify (s : Profile) (pk m tp pre : Bytes) : Bool :=
  match equation s pk m pre, unpack tp with
  | some row, some t =>
    let q := plus [base row.response,times (n-row.e) row.key]
    let u := plus [row.nonce,negate t]
    u.z != 0 && q.z == u.z && q.x == u.x && q.y == u.y
  | _, _ => false

def preSign (s : Profile) (sk m aux tp : Bytes) : Option Bytes := do
  let pk ← publicX sk
  guard (aux.size = 32)
  let t ← unpack tp
  let d := num sk
  let k := adaptorNonce s d pk tp m aux
  guard (k ≠ 0)
  let r := plus [base k,t]
  guard (r.z ≠ 0)
  let e := hash s "schnorr/challenge" [pack r,pk,m]
  let pre := pack r ++ be 66 (response k e d)
  guard (preVerify s pk m tp pre)
  return pre

def adapt (pre t : Bytes) : Option Bytes := do
  guard (pre.size = 132 ∧ t.size = 66)
  let r := pre.extract 0 66
  let z := num (pre.extract 66 132)
  let y := num t
  guard (z < n ∧ 0 < y ∧ y < n)
  let _ ← unpack r
  return r ++ be 66 ((z+y)%n)

def adaptChecked (s : Profile) (pk m tp pre t : Bytes) : Option Bytes := do
  let pub ← publicX t
  guard (pub = tp ∧ pre.extract 0 66 ≠ tp)
  let sig ← adapt pre t
  guard (verify s pk m sig)
  return sig

def extract (pre sig tp : Bytes) : Option Bytes := do
  guard (pre.size = 132 ∧ sig.size = 132)
  let r := pre.extract 0 66
  let z := num (pre.extract 66 132)
  let s := num (sig.extract 66 132)
  guard (sig.extract 0 66 = r ∧ z < n ∧ s < n)
  let _ ← unpack r
  let y := (s + n - z) % n
  guard (y ≠ 0 ∧ pack (base y) = tp)
  return be 66 y

end P521.Spec
