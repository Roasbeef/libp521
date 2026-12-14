import PointModel

namespace P521.Spec.Triple

-- The signer packs the affine coordinates of the projective result.
def packedEncoding (d : Nat) (pk : Bytes) : Prop :=
  let q := accumulate d 105
  pk = pack ⟨q.x*q.z^(p-2)%p,q.y*q.z^(p-2)%p,1⟩

def signNonce (sp : Profile) (d : Nat) (pk m aux : Bytes) :=
  let mask := derive sp 66 "schnorr/aux" [aux]
  let masked := (be 66 d).zipWith (· ^^^ ·) mask
  hash sp "schnorr/nonce" [masked,pk,m]

-- A failed self-check discards the candidate. The group proof shows
-- that this branch is unreachable for the response computed here.
def signTrace (sp : Profile) (x : Nat) (m aux : Bytes) (out : Option Bytes) : Prop :=
  if x < n ∧ x ≠ 0 then
    ∃ pk, packedEncoding x pk ∧
      let k := signNonce sp x pk m aux
      if k = 0 then out = none else
        ∃ r, packedEncoding k r ∧
          let e := hash sp "schnorr/challenge" [r,pk,m]
          let s := be 66 (response k e x)
          ((accepts sp pk m r s ∧ out = some (r ++ s)) ∨
            (¬accepts sp pk m r s ∧ out = none))
  else out = none

end P521.Spec.Triple
