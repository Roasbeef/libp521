import PointModel

namespace P521.Spec.Triple

-- A signer needs both the even scalar and its serialized x coordinate.
-- Keep the witnesses explicit so the Go proof can supply the values
-- it actually read from the two calls to evenKey.
def evenEncoding (d a : Nat) (pk : Bytes) : Prop :=
  let q := accumulate d 105
  a = signed d (q.y*q.z^(p-2)%p) ∧ pk = be 66 (q.x*q.z^(p-2)%p)

def signNonce (sp : Profile) (d : Nat) (pk m aux : Bytes) :=
  let mask := derive sp 66 "schnorr/aux" [aux]
  let masked := (be 66 d).zipWith (· ^^^ ·) mask
  hash sp "schnorr/nonce" [masked,pk,m]

-- A failed self-check discards the candidate. The group proof shows
-- that this branch is unreachable for the response computed here.
def signTrace (sp : Profile) (x : Nat) (m aux : Bytes) (out : Option Bytes) : Prop :=
  if x < n ∧ x ≠ 0 then
    ∃ d pk, evenEncoding x d pk ∧
      let k := signNonce sp d pk m aux
      if k = 0 then out = none else
        ∃ a r, evenEncoding k a r ∧
          let e := hash sp "schnorr/challenge" [r,pk,m]
          let s := be 66 (response a e d)
          ((accepts sp pk m r s ∧ out = some (r ++ s)) ∨
            (¬accepts sp pk m r s ∧ out = none))
  else out = none

end P521.Spec.Triple
