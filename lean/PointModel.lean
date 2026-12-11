import Spec

namespace P521.Spec

-- These are the three integers decoded from a projective Go point.
structure Triple where
  x : Nat
  y : Nat
  z : Nat

namespace Triple

def add (x y : Nat) := (x+y)%p
def minus (x y : Nat) := (x+p-y)%p
def mul (x y : Nat) := x*y%p
def triple (x : Nat) := 3*x%p

-- Specialized doubling uses two additions for the last coordinate.
def twice (a : Triple) : Triple :=
  let xx := mul a.x a.x
  let yy := mul a.y a.y
  let zz := mul a.z a.z
  let dup := fun v => add v v
  let xy := dup (mul a.x a.y)
  let yz := dup (mul a.y a.z)
  let xz := dup (mul a.x a.z)
  let u := triple (minus xz (mul coeffB zz))
  let v := triple (minus (minus (mul coeffB xz) (triple zz)) xx)
  let w := triple (minus xx zz)
  let plus := add yy u
  let neg := minus yy u
  ⟨minus (mul xy plus) (mul yz v),add (mul plus neg) (mul w v),dup (dup (mul yz yy))⟩

-- The mixed terms subtract the two diagonal products.
def sum (a b : Triple) : Triple :=
  let xx := mul a.x b.x
  let yy := mul a.y b.y
  let zz := mul a.z b.z
  let xy := minus (mul (add a.x a.y) (add b.x b.y)) (add xx yy)
  let yz := minus (mul (add a.y a.z) (add b.y b.z)) (add yy zz)
  let xz := minus (mul (add a.x a.z) (add b.x b.z)) (add xx zz)
  let u := triple (minus xz (mul coeffB zz))
  let v := triple (minus (minus (mul coeffB xz) (triple zz)) xx)
  let w := triple (minus xx zz)
  let plus := add yy u
  let neg := minus yy u
  ⟨minus (mul xy plus) (mul yz v),add (mul plus neg) (mul w v),
    add (mul yz neg) (mul xy w)⟩

end Triple
end P521.Spec
