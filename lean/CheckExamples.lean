-- Check each Lean block against the source compiled by the vector replay.
def main : IO Unit := do
  let source ← IO.FS.readFile "Spec.lean"
  for name in ["hd", "schnorr", "musig2"] do
    let path := "../docs/wiki/specs/" ++ name ++ ".md"
    let page ← IO.FS.readFile path
    let blocks := (page.splitOn "```lean\n").drop 1
    if blocks.isEmpty then
      throw <| IO.userError s!"{path}: missing Lean examples"
    for block in blocks do
      match block.splitOn "\n```" with
      | code :: _ :: _ =>
        unless !code.isEmpty && source.contains ("\n" ++ code ++ "\n") do
          throw <| IO.userError s!"{path}: example differs from Spec.lean"
      | _ => throw <| IO.userError s!"{path}: unclosed Lean block"
