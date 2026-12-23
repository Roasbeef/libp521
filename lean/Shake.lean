import Std

namespace P521

abbrev Bytes := Array UInt8

-- Each lane occupies x + 5*y and stores its bytes little-endian.
private def offsets : Array Nat := #[
  0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39,
  41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

private def constants : Array UInt64 := #[
  0x1, 0x8082, 0x800000000000808a, 0x8000000080008000,
  0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009,
  0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b,
  0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008]

private def rot (x : UInt64) (n : Nat) :=
  (x <<< n.toUInt64) ||| (x >>> (64-n).toUInt64)

private def permute (lanes : Array UInt64) : Array UInt64 := Id.run do
  let mut a := lanes
  for rc in constants do
    let mut c := Array.replicate 5 (0 : UInt64)
    for i in [:25] do
      c := c.set! (i%5) (c[i%5]! ^^^ a[i]!)
    let mut b := Array.replicate 25 (0 : UInt64)
    for i in [:25] do
      let x := i%5
      let y := i/5
      let d := c[(x+4)%5]! ^^^ rot c[(x+1)%5]! 1
      b := b.set! (y+5*((2*x+3*y)%5)) (rot (a[i]! ^^^ d) offsets[i]!)
    for i in [:25] do
      let j := 5*(i/5)
      a := a.set! i (b[i]! ^^^ ((~~~b[j+(i+1)%5]!) &&& b[j+(i+2)%5]!))
    a := a.set! 0 (a[0]! ^^^ rc)
  return a

-- The rate and domain suffix distinguish SHAKE256 from cSHAKE128.
private def squeeze (rate : Nat) (suffix : UInt8) (msg : Bytes) (size : Nat) : Bytes := Id.run do
  let mut padded := msg.push suffix
  for _ in [:(rate - padded.size % rate) % rate] do padded := padded.push 0
  let last := padded.size - 1
  padded := padded.set! last (padded[last]! ||| 0x80)
  let mut a := Array.replicate 25 (0 : UInt64)
  for i in [:padded.size] do
    let lane := i%rate/8
    a := a.set! lane (a[lane]! ^^^ (padded[i]!.toUInt64 <<< (8*(i%8)).toUInt64))
    if i%rate == rate-1 then a := permute a
  let mut out := #[]
  for i in [:size] do
    if i > 0 && i%rate == 0 then a := permute a
    out := out.push ((a[i%rate/8]! >>> (8*(i%8)).toUInt64).toUInt8)
  return out

def shake256 (msg : Bytes) (size : Nat) : Bytes :=
  squeeze 136 0x1f msg size

-- SP 800-185 encodes lengths in bits, with the exception of the bytepad
-- width. The signer uses an empty function name and a nonempty custom tag.
def cshake128 (tag msg : Bytes) (size : Nat) : Bytes := Id.run do
  if tag.isEmpty then return squeeze 168 0x1f msg size
  let bits := 8*tag.size
  let width := Nat.log2 bits / 8 + 1
  let length := (Array.range width).map fun i => (bits >>> (8*(width-1-i))).toUInt8
  let head := #[1,168,1,0,width.toUInt8] ++ length ++ tag
  let pad := Array.replicate ((168 - head.size%168)%168) (0 : UInt8)
  return squeeze 168 0x04 (head ++ pad ++ msg) size

end P521
