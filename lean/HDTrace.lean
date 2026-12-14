import PointModel
import PackedBytes

namespace P521.Spec.Triple

-- NewMaster rejects a bad length before expanding the seed. For a
-- valid length the Go code checks the scalar as 66 individual bytes.
def masterTrace (sp : Profile) (seed : Bytes) (result : Option (Bytes × Bytes)) : Prop :=
  if 32 ≤ seed.size ∧ seed.size ≤ 64 then
    ∃ d chain : Bytes,
      let node := split sp "hd/master" [seed]
      d = be 66 node.1 ∧ chain = node.2 ∧
        result = if d = Array.replicate 66 (0 : UInt8) then none else some (d,chain)
  else result = none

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
      let node := split sp label [cc,if 2^31 ≤ i then input else packSEC input,be 4 i]
      t = be 66 node.1 ∧ chain = node.2 ∧
      if num bs < n ∧ num t < n then
        ∃ d : Bytes, d = be 66 ((num bs+num t)%n) ∧
          result = if d = Array.replicate 66 (0 : UInt8) then none else some (d,chain)
      else result = none

end P521.Spec.Triple
