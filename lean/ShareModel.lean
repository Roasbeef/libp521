import PointModel

namespace P521.Spec.Triple

-- The nonce and weighted key enter the equation with their original signs.
def shareCheck (key first second : Triple) (z b e w : Nat) : Prop :=
  let r := first.sum (second.scanDigits b 130)
  let lhs := accumulate z 105
  let rhs := r.sum (key.scanDigits (e*w%n) 130)
  mul lhs.x rhs.z = mul rhs.x lhs.z ∧ mul lhs.y rhs.z = mul rhs.y lhs.z

-- These are the checks and coordinates produced by a successful
-- packed point parse. The wire width bounds the parity bit.
def decoded (bs : Bytes) (q : Triple) : Prop :=
  let x := num bs % 2^527
  let bit := num bs / 2^527
  let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
  let root := rhs^(2^519)%p
  (x < p ∧ bit ≤ 1 ∧ root*root%p = rhs) ∧
    q = ⟨x,if root%2 = bit then root else (p-root)%p,1⟩

end P521.Spec.Triple
