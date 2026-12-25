import PointModel
open P521 P521.Spec

set_option exponentiation.threshold 2048

-- Record all three coordinates. Comparing only the affine point would
-- miss a change to the scale that the next window receives.
private def emit (name : String) (d z : Nat) (q : Triple) : IO Unit := do
  let digits := "0123456789abcdef".toList.toArray
  let mut line := name
  for x in [d,z,q.x,q.y,q.z] do
    line := line.push ' '
    for b in be 66 x do
      line := (line.push digits[b.toNat/16]!).push digits[b.toNat%16]!
  IO.println line

def main : IO Unit := do
  for (d,z) in [(0,1),(0,p-1),(1,1),(1,2^63),(1,p-1),(n-1,2^512),(29,2^128),(521,2^320)] do
    let a := base d
    let q : Triple := if d = 0 then ⟨0,z,0⟩ else ⟨a.x*z%p,a.y*z%p,z⟩
    emit "double" d z q.fourDoubles
  let g : Triple := ⟨G.x,G.y,1⟩
  for e in [0,1,15,16,17,2^63,2^64,2^127,2^128,2^191,2^192,2^252,2^255,2^256-1] do
    emit "challenge" e 1 (g.mulChallenge e)
