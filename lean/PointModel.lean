import Spec
import TangentState

namespace P521.Spec

-- Even an abstract profile returning more than 32 bytes cannot make
-- verification read a 65th window. A real 32-byte reply already fits.
theorem shortChallenge_lt (sp : Profile) (parts : List Bytes) :
    shortChallenge sp parts < 2^256 :=
  Nat.mod_lt _ (by decide : 0 < 2^256)

theorem shortChallenge_lt_n (sp : Profile) (parts : List Bytes) :
    shortChallenge sp parts < n :=
  Nat.lt_trans (shortChallenge_lt sp parts) (by decide)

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

-- Row zero is implicit. Each pass fills the next pair of rows.
def row (a : Triple) (i : Nat) : Triple :=
  if i = 0 then ⟨0,1,0⟩ else if i = 1 then a else
    let d := (row a (i/2)).twice
    if i%2 = 0 then d else d.sum a
termination_by i

-- The accumulator contains the high bit followed by n four-bit digits.
def scanDigits (a : Triple) (k : Nat) : Nat → Triple
  | 0 => if k = 0 then ⟨0,1,0⟩ else a
  | n+1 => (scanDigits a (k/16) n).twice.twice.twice.twice.sum (a.row (k%16))

open Tangent in
-- The Go loop runs the general step three times, then breaks on i = 3.
def rawDoubles (a : Triple) : Triple :=
  let s := start add minus mul a.x a.y a.z
  let next := step add minus mul false
  let t := step add minus mul true (next (next (next s)))
  Tangent.finish add mul Triple.mk t

def fourDoubles (a : Triple) : Triple :=
  let r := rawDoubles a
  ⟨r.x, r.y ||| (if a.z = 0 then 1 else 0), r.z⟩

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 6000 in
theorem rawDoubles_infinity (a : Triple) (hz : a.z = 0) : rawDoubles a = ⟨0,0,0⟩ := by
  have zeroStep (b : Bool) : Tangent.step add minus mul b ⟨0,0,0,0⟩ = ⟨0,0,0,0⟩ := by
    cases b <;> simp [Tangent.step,add,minus,mul]
  have zeroStart : Tangent.start add minus mul a.x a.y a.z = ⟨0,0,0,0⟩ := by
    simp [Tangent.start,hz,mul,add]
  simp only [rawDoubles,zeroStart,zeroStep]
  rfl

theorem fourDoubles_infinity (a : Triple) (hz : a.z = 0) :
    fourDoubles a = ⟨0,1,0⟩ := by
  simp [fourDoubles,rawDoubles_infinity a hz,hz]

-- A challenge is always 256 bits. The accumulator starts at infinity.
def windows (a : Triple) (e : Nat) : Nat → Triple
  | 0 => ⟨0,1,0⟩
  | i+1 => (windows a (e/16) i).fourDoubles.sum (a.row (e%16))

def mulChallenge (a : Triple) (e : Nat) := windows a e 64

-- The last loop of lookupBase selects Y or its additive inverse.
def signedRow (a : Triple) (d sign : Nat) : Triple :=
  let r := a.row d
  if sign = 0 then r else ⟨r.x,(p-r.y%p)%p,r.z⟩

-- Doubling the last multiple of a row advances its weight by 32.
def generatorPower : Nat → Triple
  | 0 => ⟨G.x,G.y,1⟩
  | i+1 => ((generatorPower i).row 16).twice

-- Each sign bit becomes the carry into the next row.
def carryIn (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => signBit (k/32^i)

theorem carry_bound (k i : Nat) : carryIn k i ≤ 1 := by
  cases i <;> simp only [carryIn,signBit] <;> omega

def accumulate (k : Nat) : Nat → Triple
  | 0 => ⟨0,1,0⟩
  | i+1 =>
    let x := k/32^i
    (accumulate k i).sum ((generatorPower i).signedRow (magnitude x (carryIn k i)) (signBit x))

end Triple
end P521.Spec

namespace P521.Spec.Triple

set_option exponentiation.threshold 2048

-- Keep the two signature halves separate. The Go proof supplies the
-- split at byte 66. Both the challenge and the final comparison use
-- the original bytes of r, including any leading zeros.
def accepts (sp : Profile) (pk m r sBytes : Bytes) : Prop :=
  let x := num pk % 2^527
  let parity := num pk / 2^527
  let rhs := (((x*x%p + p - 3)%p*x)%p + coeffB)%p
  let y := rhs^(2^519)%p
  let key : Triple := ⟨x,if y%2 = parity then y else (p-y)%p,1⟩
  let s := num sBytes
  let e := shortChallenge sp [r,pk,m]
  let t := key.mulChallenge e
  let nonce := (accumulate s 105).sum ⟨t.x,(p-t.y)%p,t.z⟩
  (x < p ∧ parity ≤ 1 ∧ y*y%p = rhs) ∧ s < n ∧
    nonce.z ≠ 0 ∧ pack ⟨nonce.x*nonce.z^(p-2)%p,nonce.y*nonce.z^(p-2)%p,1⟩ = r

end P521.Spec.Triple
