import Packed

open P521 P521.Spec P521.Packed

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
  let input := Packed.derive inspect 130 label parts
  let stream := Packed.derive shake 130 label parts
  let pk := pointBytesOf node.1
  let id := Packed.derive shake 32 "hd/id" [pk]
  let envelope := fun (kind : UInt8) (key : Bytes) =>
    text "P521" ++ #[6,1,kind,depth.toUInt8] ++ parent ++ be 4 index ++ node.2 ++ key
  [(label ++ ".input",input), (label ++ ".stream",stream),
   (label ++ ".scalar",be 66 (num (stream.extract 0 66) % 2^521 % n)),
   (label ++ ".id",id), (label ++ ".private",envelope 0 (be 66 node.1)),
   (label ++ ".public",envelope 1 pk)]

-- Exercise both parities of the final nonce.
def adaptorRecords : List (String × Bytes) := Id.run do
  let m := text "libp521"
  let mut out := [("public",pointBytesOf 3)]
  for (label,t) in [("even",7),("odd",9)] do
    let (pre,sig,secret) := adaptor shake 3 t m (be 32 4)
    out := out ++ [(label ++ ".adaptor",pointBytesOf t),(label ++ ".presignature",pre),
      (label ++ ".signature",sig),(label ++ ".secret",secret)]
  return out

-- A public nonce pair and an adaptor pre-signature each still take
-- 132 bytes. Only final signatures use the shared header.
private def emit (compact : Bool) (name : String) (bytes : Bytes) : IO Unit := do
  if compact && (name == "signature" || name == "combined" || name.endsWith ".signature") then
    let head := bytes[0]! ||| (bytes[66]! <<< 1)
    let wire := #[head] ++ bytes.extract 1 66 ++ bytes.extract 67 132
    IO.println s!"{name} {hexBytes wire}"
  else
    IO.println s!"{name} {hexBytes bytes}"

def main (args : List String) : IO Unit := do
  let compact := args.contains "--compact"
  let args := args.erase "--compact"
  if args == ["adaptor"] then
    for (name,bytes) in adaptorRecords do
      emit compact name bytes
    return

  -- Use separate fresh inputs for each nonce generation mode.
  if args == ["preprocess"] then
    for (name,bytes) in Packed.musigPair shake 3 5 (be 32 1) (be 32 10) (be 32 11) true do
      emit compact name bytes
    return

  if args == ["tweaked"] then
    for (name,bytes) in Packed.musigPair shake 3 5 (be 32 1) (be 32 12) (be 32 13)
        false true 18 do
      emit compact name bytes
    return

  if args == ["session"] then
    for (name,bytes) in Packed.musigPair shake 3 5 (be 32 1) (be 32 8) (be 32 9) do
      emit compact name bytes
    return

  let s := shake
  let seed := (Array.range 64).map Nat.toUInt8
  let master := Packed.split s "hd/master" [seed]
  let hard := Packed.child s master (2^31+7)
  let normal := Packed.child s hard 42
  if args == ["hd"] then
    let second := Packed.child s normal 17
    let fp := fun (d : Nat) => (Packed.derive s 32 "hd/id" [pointBytesOf d]).extract 0 4
    let records := hdRecord "hd/master" [seed] master 0 0 (be 4 0) ++
      hdRecord "hd/hardened" [master.2,be 66 master.1,be 4 (2^31+7)]
        hard 1 (2^31+7) (fp master.1) ++
      hdRecord "hd/normal" [hard.2,pointBytesOf hard.1,be 4 42] normal 2 42 (fp hard.1) ++
      hdRecord "hd/normal" [normal.2,pointBytesOf normal.1,be 4 17] second 3 17 (fp normal.1)
    for (name,bytes) in records do
      emit compact name bytes
    return

  let m := text "libp521"
  let node := fun (x : Nat × Bytes) => be 66 x.1 ++ x.2
  let vectors := [("master",node master),("hardened",node hard),
    ("normal",node normal),("normalPub",pointBytesOf normal.1),
    ("public",pointBytesOf 3),("signature",Packed.schnorr s 3 m (be 32 4))] ++
    Packed.musigPair s 3 5 m (be 32 6) (be 32 7)
  for (name,bytes) in vectors do
    emit compact name bytes
