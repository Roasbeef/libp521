import Drafts

namespace P521.Spec

-- Adaptor signatures reuse the Schnorr verifier unchanged. A pre-signature
-- carries the full nonce point, so these definitions live apart from it.

def negate (q : J) : J := ⟨q.x, sub 0 q.y, q.z⟩

def adaptorNonce (s : Profile) (a : Nat) (pk tp m aux : Bytes) :=
  let masked := (be 66 a).zipWith (· ^^^ ·) (derive s 66 "schnorr/aux" [aux])
  hash s "schnorr/adaptor/nonce" [masked,pk,tp,m]

def preVerify (s : Profile) (pk m tp pre : Bytes) : Bool :=
  match liftX pk 0, unpack tp, unpack (pre.extract 0 67) with
  | some key, some t, some r =>
    let z := num (pre.extract 67 133)
    let e := hash s "schnorr/challenge" [pre.extract 1 67,pk,m]
    let q := plus [base z,times (n-e) key]
    let u := plus [r,negate t]
    let w := if r.y % 2 = 0 then u else negate u
    pre.size == 133 && z < n && u.z != 0 && q.z == w.z && q.x == w.x && q.y == w.y
  | _, _, _ => false

def preSign (s : Profile) (sk m aux tp : Bytes) : Option Bytes := do
  let pk ← publicX sk
  guard (aux.size = 32)
  let t ← unpack tp
  let d := num sk
  let a := signed d (base d).y
  let k := adaptorNonce s a pk tp m aux
  guard (k ≠ 0)
  let r := plus [base k,t]
  guard (r.z ≠ 0)
  let e := hash s "schnorr/challenge" [be 66 r.x,pk,m]
  let pre := pack r ++ be 66 (response (signed k r.y) e a)
  guard (preVerify s pk m tp pre)
  return pre

def adapt (pre t : Bytes) : Option Bytes := do
  guard (pre.size = 133 ∧ t.size = 66)
  let tag := pre[0]!.toNat
  let z := num (pre.extract 67 133)
  let y := num t
  guard ((tag = 2 ∨ tag = 3) ∧ z < n ∧ 0 < y ∧ y < n)
  return pre.extract 1 67 ++ be 66 ((z + signed y tag) % n)

def adaptChecked (s : Profile) (pk m tp pre t : Bytes) : Option Bytes := do
  guard (t.size = 66 ∧ compressed (num t) = tp)
  let sig ← adapt pre t
  guard (verify s pk m sig)
  return sig

def extract (pre sig tp : Bytes) : Option Bytes := do
  guard (pre.size = 133 ∧ sig.size = 132)
  let tag := pre[0]!.toNat
  let z := num (pre.extract 67 133)
  let s := num (sig.extract 66 132)
  guard ((tag = 2 ∨ tag = 3) ∧ sig.extract 0 66 = pre.extract 1 67 ∧ z < n ∧ s < n)
  let y := signed ((s + n - z) % n) tag
  guard (y ≠ 0 ∧ compressed y = tp)
  return be 66 y

end P521.Spec
