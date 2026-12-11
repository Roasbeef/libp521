import Spec

open P521 P521.Spec

def hexBytes (a : Bytes) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for b in a do
    out := (out.push digits[b.toNat/16]!).push digits[b.toNat%16]!
  return out

def main (args : List String) : IO Unit := do
  -- The public Session API binds a fixed 32-byte message.
  if args == ["session"] then
    for (name,bytes) in musigPair shake 3 5 (be 32 1) (be 32 8) (be 32 9) do
      IO.println s!"{name} {hexBytes bytes}"
    return

  let s := shake
  let seed := (Array.range 64).map Nat.toUInt8
  let master := split s "hd/master" [seed]
  let hard := child s master (2^31+7)
  let normal := child s hard 42
  let m := text "libp521"
  let node := fun (x : Nat × Bytes) => be 66 x.1 ++ x.2
  let vectors := [("master",node master),("hardened",node hard),
    ("normal",node normal),("normalPub",compressed normal.1),
    ("public",be 66 (base 3).x),("signature",schnorr s 3 m (be 32 4))] ++
    musigPair s 3 5 m (be 32 6) (be 32 7)
  for (name,bytes) in vectors do
    IO.println s!"{name} {hexBytes bytes}"
