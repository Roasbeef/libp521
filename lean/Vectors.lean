import Adaptor
import MuSigExtensions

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
  let pk := pack (base node.1)
  let id := derive shake 32 "hd/id" [pk]
  let envelope := fun (kind : UInt8) (key : Bytes) =>
    text "P521" ++ #[4,1,kind,depth.toUInt8] ++ parent ++ be 4 index ++ node.2 ++ key
  [(label ++ ".input",input), (label ++ ".stream",stream),
   (label ++ ".scalar",be 66 (num (stream.extract 0 66) % n)),
   (label ++ ".id",id), (label ++ ".private",envelope 0 (be 66 node.1)),
   (label ++ ".public",envelope 1 pk)]

-- Secret 3 pre-signs `libp521` under 5G and 7G. The first nonce point
-- has even y and the second odd y, and completion preserves each packed nonce.
def adaptorRecords : List (String × Bytes) := Id.run do
  let m := text "libp521"
  let mut out := [("public",pack (base 3))]
  for (label,t) in [("even",5),("odd",7)] do
    let tp := pack (base t)
    let pre := (preSign shake (be 66 3) m (be 32 4) tp).getD #[]
    let sig := (adaptChecked shake (pack (base 3)) m tp pre (be 66 t)).getD #[]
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

  if args == ["tweaked"] then
    let some rows := extendedSession shake | throw (IO.userError "invalid tweaked session")
    for (name,bytes) in rows do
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
    let second := child s normal 17
    let fp := fun (d : Nat) => (derive s 32 "hd/id" [pack (base d)]).extract 0 4
    let records := hdRecord "hd/master" [seed] master 0 0 (be 4 0) ++
      hdRecord "hd/hardened" [master.2,be 66 master.1,be 4 (2^31+7)]
        hard 1 (2^31+7) (fp master.1) ++
      hdRecord "hd/normal" [hard.2,pack (base hard.1),be 4 42] normal 2 42 (fp hard.1) ++
      hdRecord "hd/normal" [normal.2,pack (base normal.1),be 4 17] second 3 17 (fp normal.1)
    for (name,bytes) in records do
      IO.println s!"{name} {hexBytes bytes}"
    return

  let m := text "libp521"
  let node := fun (x : Nat × Bytes) => be 66 x.1 ++ x.2
  let vectors := [("master",node master),("hardened",node hard),
    ("normal",node normal),("normalPub",pack (base normal.1)),
    ("public",pack (base 3)),("signature",schnorr s 3 m (be 32 4))] ++
    musigPair s 3 5 m (be 32 6) (be 32 7)
  for (name,bytes) in vectors do
    IO.println s!"{name} {hexBytes bytes}"
