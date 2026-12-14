import PointModel
import PackedBytes

namespace P521.Spec.Triple

def withChain (q : Triple) (chain : Bytes) : Option (Bytes × Bytes) :=
  if q.z = 0 then none else
    some (#[UInt8.ofNat (2 + q.y*q.z^(p-2)%p%2)] ++ be 66 (q.x*q.z^(p-2)%p),chain)

-- The Go parser subtracts two in a byte before checking the parity.
-- Keeping that subtraction here also accounts for a malformed prefix.
def publicTrace (sp : Profile) (tag : UInt8) (bs cc : Bytes) (i : Nat)
    (result : Option (Bytes × Bytes)) : Prop :=
  let node := split sp "hd/normal" [cc,packSEC (#[tag] ++ bs),be 4 i]
  ∃ t chain, t = be 66 node.1 ∧ chain = node.2 ∧
    let x := num bs
    let bit := (tag - 2).toNat
    let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
    let y := rhs^(2^519)%p
    if (x < p ∧ bit ≤ 1 ∧ y*y%p = rhs) ∧ num t < n then
      let a : Triple := ⟨x,if y%2 = bit then y else (p-y)%p,1⟩
      let q := a.sum (accumulate (num t) 105)
      result = withChain q chain
    else result = none

end P521.Spec.Triple
