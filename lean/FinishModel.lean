import RoundModel

namespace P521.Spec.Triple

-- A generated key and each generated commitment travel through
-- compression before the callback parses them again.
structure Encoded where
  tag : UInt8
  body : Bytes

def Encoded.fromScalar (k : Encoded) (d : Nat) :=
  secBytes (accumulate d 105) (#[k.tag] ++ k.body)

def Encoded.reads (k : Encoded) (q : Triple) := decoded k.tag k.body q

def localCheck (key u v : Encoded) (z b e w odd : Nat) :=
  ∃ q a c, key.reads q ∧ u.reads a ∧ v.reads c ∧ shareCheck q a c z b e w odd

-- The preconditions here concern the actual values carried through
-- Start. A failed self-check would leave the response absent.
def finishTrace (d k1 k2 b e w odd : Nat) (out : Option Bytes) : Prop :=
  ∃ key u v : Encoded, key.fromScalar d ∧ u.fromScalar k1 ∧ v.fromScalar k2 ∧
    let z := response (signed ((k1+b*k2)%n) odd) e (w*d)
    (localCheck key u v z b e w odd ∧ out = some (be 66 z)) ∨
    (¬localCheck key u v z b e w odd ∧ out = none)

end P521.Spec.Triple
