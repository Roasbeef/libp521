import PointModel

namespace P521.Spec.Triple

-- The normal transcript uses the public parent. Hardened derivation
-- feeds the original 66 private bytes to the expansion instead.
def privateInput (bs : Bytes) (i : Nat) (label : String) (input : Bytes) : Prop :=
  if 2^31 ≤ i then label = "hd/hardened" ∧ input = bs
  else
    let q := accumulate (num bs) 105
    label = "hd/normal" ∧ q.z ≠ 0 ∧
      input = #[UInt8.ofNat (2 + q.y*q.z^(p-2)%p%2)] ++ be 66 (q.x*q.z^(p-2)%p)

-- A failed scalar check or a zero child leaves no extended key.
def privateTrace (sp : Profile) (bs cc : Bytes) (i : Nat)
    (result : Option (Bytes × Bytes)) : Prop :=
  ∃ label input, privateInput bs i label input ∧
    ∃ (t chain : Bytes),
      let node := split sp label [cc,input,be 4 i]
      t = be 66 node.1 ∧ chain = node.2 ∧
      if num bs < n ∧ num t < n then
        ∃ d : Bytes, d = be 66 ((num bs+num t)%n) ∧
          result = if d = Array.replicate 66 (0 : UInt8) then none else some (d,chain)
      else result = none

end P521.Spec.Triple
