import Waystone

open P521 P521.Spec P521.Waystone

private def hexBytes (a : Bytes) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut out := ""
  for b in a do
    out := (out.push digits[b.toNat/16]!).push digits[b.toNat%16]!
  return out

private def pair := Packed.musigPairWith point challenge shake 3 5

-- Hold the wallet path fixed across the signing change. In particular,
-- normalPub is the HD encoding and public is the signer's encoding.
private def records (mode : String) : Option (List (String × Bytes)) := do
  let m := text "libp521"
  let aux := be 32 4
  let msg := be 32 1
  match mode with
  | "preprocess" => return pair msg (be 32 10) (be 32 11) true false 0
  | "tweaked" => return pair msg (be 32 12) (be 32 13) false true 18
  | "session" => return pair msg (be 32 8) (be 32 9) false false 0
  | "adaptor" =>
    let mut out := [("public",pointOf 3)]
    for (label,t) in [("even",9),("odd",7)] do
      let (pre,sig,secret) ← Waystone.adaptor 3 t m aux
      out := out ++ [(label ++ ".adaptor",pointOf t),(label ++ ".presignature",pre),
        (label ++ ".signature",sig),(label ++ ".secret",secret)]
    return out
  | "expanded" | "signing" =>
    let seed := (Array.range 64).map Nat.toUInt8
    let master := Packed.split shake "hd/master" [seed]
    let hard := Packed.child shake master (2^31+7)
    let normal := Packed.child shake hard 42
    let node := fun (x : Nat × Bytes) => be 66 x.1 ++ x.2
    let sig ← sign cxof 3 m aux
    let mut out := [("master",node master),("hardened",node hard),("normal",node normal),
      ("normalPub",Packed.pointBytesOf normal.1),("public",pointOf 3),("signature",sig)] ++
      pair m (be 32 6) (be 32 7) false false 0
    if mode == "signing" then
      let alt ← sign alternative 3 m aux
      out := out ++ [("alternative.signature",alt)]
    return out
  | _ => none

def main (args : List String) : IO Unit := do
  let [mode] := args | throw (IO.userError "expected a vector name")
  let some rows := records mode | throw (IO.userError s!"invalid vector {mode}")
  for (name,b) in rows do
    let finalSig := name == "signature" || name == "combined" || name.endsWith ".signature"
    let wire := if mode != "expanded" && finalSig then compact b else b
    IO.println s!"{name} {hexBytes wire}"
