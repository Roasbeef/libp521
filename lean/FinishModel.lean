import RoundModel

namespace P521.Spec.Triple

def localCheck (key u v : Bytes) (z b e w : Nat) :=
  ∃ q a c, decoded key q ∧ decoded u a ∧ decoded v c ∧ shareCheck q a c z b e w

-- The preconditions here concern the actual values carried through
-- Start. A failed self-check would leave the response absent.
def finishTrace (d k1 k2 b e w : Nat) (out : Option Bytes) : Prop :=
  ∃ key u v : Bytes, packedBytes (accumulate d 105) key ∧
    packedBytes (accumulate k1 105) u ∧ packedBytes (accumulate k2 105) v ∧
    let z := response ((k1+b*k2)%n) e (w*d)
    (localCheck key u v z b e w ∧ out = some (be 66 z)) ∨
    (¬localCheck key u v z b e w ∧ out = none)

end P521.Spec.Triple
