import PointModel

namespace P521.Spec.Triple

-- The signer weight already includes the aggregate key sign. Only
-- the combined nonce changes sign with the aggregate nonce parity.
def shareCheck (key first second : Triple) (z b e w odd : Nat) : Prop :=
  let r := first.sum (second.scanDigits b 130)
  let signedR := if odd = 0 then r else (⟨r.x,(p-r.y)%p,r.z⟩ : Triple)
  let lhs := accumulate z 105
  let rhs := signedR.sum (key.scanDigits (e*w%n) 130)
  mul lhs.x rhs.z = mul rhs.x lhs.z ∧ mul lhs.y rhs.z = mul rhs.y lhs.z

-- These are the checks and coordinates produced by a successful
-- compressed point parse. The tag subtraction uses byte arithmetic.
def decoded (tag : UInt8) (bs : Bytes) (q : Triple) : Prop :=
  let x := num bs
  let bit := (tag-2).toNat
  let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
  let root := rhs^(2^519)%p
  (x < p ∧ bit ≤ 1 ∧ root*root%p = rhs) ∧
    q = ⟨x,if root%2 = bit then root else (p-root)%p,1⟩

end P521.Spec.Triple
