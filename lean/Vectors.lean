import Adaptor

open P521 P521.Spec

def hexBytes (a : Bytes) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for b in a do
    out := (out.push digits[b.toNat/16]!).push digits[b.toNat%16]!
  return out

-- Expose the exact bytes handed to SHAKE without duplicating the framing.
def hdRecord (label : String) (parts : List Bytes) (node : Nat × Bytes)
    (depth index : Nat) (parent : Bytes) : List (String × Bytes) :=
  let inspect : Profile := ⟨shake.id,fun input _ => input⟩
  let input := derive inspect 130 label parts
  let stream := derive shake 130 label parts
  let pk := compressed node.1
  let id := derive shake 32 "hd/id" [pk]
  let envelope := fun (kind : UInt8) (key : Bytes) =>
    text "P521" ++ #[2,1,kind,depth.toUInt8] ++ parent ++ be 4 index ++ node.2 ++ key
  [(label ++ ".input",input), (label ++ ".stream",stream),
   (label ++ ".scalar",be 66 (num (stream.extract 0 66) % n)),
   (label ++ ".id",id), (label ++ ".private",envelope 0 (#[0] ++ be 66 node.1)),
   (label ++ ".public",envelope 1 pk)]

-- Secret 3 pre-signs `libp521` under 2G and 7G. The first nonce point
-- has even y and the second odd y, so both completion signs appear.
def adaptorRecords : List (String × Bytes) := Id.run do
  let m := text "libp521"
  let mut out := [("public",be 66 (base 3).x)]
  for (label,t) in [("even",2),("odd",7)] do
    let tp := compressed t
    let pre := (preSign shake (be 66 3) m (be 32 4) tp).getD #[]
    let sig := (adaptChecked shake (be 66 (base 3).x) m tp pre (be 66 t)).getD #[]
    out := out ++ [(label ++ ".adaptor",tp),(label ++ ".presignature",pre),
      (label ++ ".signature",sig),(label ++ ".secret",(extract pre sig tp).getD #[])]
  return out

def main (args : List String) : IO Unit := do
  if args == ["adaptor"] then
    for (name,bytes) in adaptorRecords do
      IO.println s!"{name} {hexBytes bytes}"
    return

  -- Use separate fresh inputs for each nonce generation mode.
  if args == ["preprocess"] then
    for (name,bytes) in musigPair shake 3 5 (be 32 1) (be 32 10) (be 32 11) true do
      IO.println s!"{name} {hexBytes bytes}"
    return

  if args == ["session"] then
    for (name,bytes) in musigPair shake 3 5 (be 32 1) (be 32 8) (be 32 9) do
      IO.println s!"{name} {hexBytes bytes}"
    return

  let s := shake
  let seed := (Array.range 64).map Nat.toUInt8
  let master := split s "hd/master" [seed]
  let hard := child s master (2^31+7)
  let normal := child s hard 42
  if args == ["hd"] then
    let fp := fun (d : Nat) => (derive s 32 "hd/id" [compressed d]).extract 0 4
    let records := hdRecord "hd/master" [seed] master 0 0 (be 4 0) ++
      hdRecord "hd/hardened" [master.2,be 66 master.1,be 4 (2^31+7)]
        hard 1 (2^31+7) (fp master.1) ++
      hdRecord "hd/normal" [hard.2,compressed hard.1,be 4 42] normal 2 42 (fp hard.1)
    for (name,bytes) in records do
      IO.println s!"{name} {hexBytes bytes}"
    return

  let m := text "libp521"
  let node := fun (x : Nat × Bytes) => be 66 x.1 ++ x.2
  let vectors := [("master",node master),("hardened",node hard),
    ("normal",node normal),("normalPub",compressed normal.1),
    ("public",be 66 (base 3).x),("signature",schnorr s 3 m (be 32 4))] ++
    musigPair s 3 5 m (be 32 6) (be 32 7)
  for (name,bytes) in vectors do
    IO.println s!"{name} {hexBytes bytes}"
