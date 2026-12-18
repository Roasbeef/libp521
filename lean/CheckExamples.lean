-- Keep every displayed definition and collapsed proof tied to its source.
def main (args : List String) : IO Unit := do
  let [archive] := args | throw <| IO.userError "Use lean/check.sh to supply the draft 1 sources."
  let packed ← ["Packed", "PackedProofs"].mapM fun name =>
    IO.FS.readFile s!"{name}.lean"
  let current ← ["Spec", "Drafts", "MuSigExtensions", "PackedProofs", "Envelope",
      "Batch", "BatchBound", "Compact"].mapM fun name => IO.FS.readFile s!"{name}.lean"
  let original ← ["Spec", "Drafts", "Group", "Coordinates", "Batch",
      "HDTrace", "MasterExact", "MasterWalk", "PublicAll", "AccountPath", "HDPath", "DraftVerify", "DraftHD", "Envelope", "DraftBatch", "BatchCases", "BatchSingle", "BatchBound", "BatchMask", "DraftCount", "WireCount", "DraftShare", "DraftAttempt", "DraftRound",
      "DraftRoster", "SessionRound", "Registration", "PairRecords", "Adaptor", "AdaptorGroup",
      "../lean-vcv/MuSigScope", "../lean-vcv/MuSigWide",
      "../lean-vcv/MuSigRawLive"].mapM fun name =>
    IO.FS.readFile s!"{archive}/lean/{name}.lean"
  for (name,required) in [
      ("hd", ["split","master","neuter","child","privateChild","publicChild","walk",
        "fingerprint","readNode","writeNode","normal_child","node_roundtrip"]),
      ("schnorr", ["publicX","shortChallenge","schnorr","signChecked","equation","verify",
        "join","pointHead","scalarHead","packList","unpackList","encode","decode",
        "decode_encode","encode_decode","coefficient","batch","verify_response","aggregate","cancellation_bound"]),
      ("musig2", ["roster","applyTweaks","start","reserve","claim","claim_once","register",
        "assemble","attempt","prepare","share","checkShare","combine","extendedSession",
        "consumed","aggregate_tweaked"]),
      ("packed", ["word","pack","roundtrip","hash","shortChallenge","split","child","schnorr","share","complete","extract"]),
      ("hd-v1", ["split","master","neuter","child","privateChild","publicChild","walk",
              "fingerprint","readNode","writeNode","public_derivation","neuter_path",
              "normal_walk_exact","masterTrace","master_exact","walk_result","master_walk",
              "finite_scalar","public_bytes","public_walk_bytes","account_branches","nodeValid","node_export","node_roundtrip","node_canonical"]),
      ("schnorr-v1", ["hash","publicX","schnorr","signChecked","equation","verify","coefficient",
                   "batch","normalize_key","schnorr_response","aggregate","complete","unique_weight",
                   "verify_iff","checked_exact","trace_checked","batch_agrees",
                   "empty_batch","malformed","singleton","draw_failure","passes","single_failure",
                   "cancels","cancellation_bound","ordered_bound",
                   "sample_iff","sample_count","assignment_count","samples","byte_bound","parsed_rows","draft_bound","wire_bound","trace_single"]),
      ("musig2-v1", ["hash","ordered","register","assemble","local_slot","roster","start","prepare",
                  "share","checkShare","combine","attempt",
                  "musigPair","pair_records","aggregate_verified","consumed","attempt_exact","attempt_finish",
                  "attempt_success","assembled_success",
                  "checkShare_exact","combine_exact",
                  "combine_round","checked_combination","unique_share","local_slot_result",
                  "registration","register_rejected","registered_session",
                  "Target.CrossRelease","ordered_split","wide_live_bound",
                  "prefixAt","nonceDraw","nonce_cost","raw_live_bound"]),
      ("adaptor", ["adaptorNonce","preSign","preVerify","adapt","adaptChecked","extract","adapt_scalar",
                   "extract_scalar","presign_equation","adapt_equation","extract_equation"])] do
    let active := ["hd", "schnorr", "musig2"].contains name
    let sources := if name == "packed" then packed else if active then current else original
    let path := "../docs/wiki/specs/" ++ name ++ ".md"
    let page ← IO.FS.readFile path
    let mut displayed := ""
    for block in (page.splitOn "```lean\n").drop 1 do
      match block.splitOn "\n```" with
      | code :: _ :: _ =>
        for excerpt in code.splitOn "\n\n" do
          unless !excerpt.isEmpty && sources.any (·.contains ("\n" ++ excerpt ++ "\n\n")) do
            throw <| IO.userError s!"{path}: excerpt differs from source: {excerpt.take 60}"
        displayed := displayed ++ "\n" ++ code
      | _ => throw <| IO.userError s!"{path}: unclosed Lean block"
    -- Both generations include the framing and point codec in each protocol.
    let shared := if active then ["frame","derive","hash","pack","unpack","liftX"]
      else if name == "adaptor" || name == "packed" then [] else
      ["liftX","unpack","frame","derive","root_check","lift_recovers"]
    for decl in shared ++ required do
      unless ["def ", "theorem "].any (fun k => displayed.contains ("\n" ++ k ++ decl ++ " ")) do
        throw <| IO.userError s!"{path}: missing {decl}"
