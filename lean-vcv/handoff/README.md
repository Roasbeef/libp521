# P-521 Schnorr proof handoff

This records the original handoff for draft PR #1. See the
[current proof inventory](../README.md) for subsequent work. Start with the repository's
`lean-vcv` workspace (Lean 4.36.0 and the VCVio pin in its manifest):
`cd lean-vcv && lake build Security`. The build audits theorems for
unexpected axioms. The standalone arithmetic proofs and vectors retain
Lean 4.34.1.

## Checked pieces

1. `SchnorrWireExperiment.byteGame_raw` ties the byte adversary to the shared
   XOF frontend. Its verification and signing equations match the checked
   byte model; the proof uses a bounded, prefix-consistent oracle, not
   concrete SHAKE256.
2. `SchnorrPrefixNonce.prefix_nonce_split` separates the roles up to a
   cross-role hit. `SchnorrLogCoverage.compiled_overlap_witness` proves
   that an overlap in the executed signing/probe prefix yields a
   normalized-key witness from the actual mask and probe logs. The subsequent
   `byte_overlap_witness` includes the final verification call.
3. `SchnorrPrivateRelabel.relabel_roles_run` reindexes the split private
   cache by the public (mask, message) tag at a fixed key. The
   distribution change uses `SchnorrPrefixUniform.liftRaw_run`.
   `SchnorrSignatureMemo.mixed_run_exact` proves equivalence of the
   nonce-cache and memoized-signature games, including zero failures.
4. `SchnorrChallengeCoupling.router_run` proves the public challenge
   cache/byte completion equality. `SchnorrOverlapForgery` defines the
   terminal typed witness branch and proves its fresh-message and
   response facts. `SchnorrAdapterBudget.augmented_budget` checks the
   typed budget `qS, qH + qS + 1` including eager completion and that
   terminal branch.

## Integration after handoff

The adjacent `.lean.txt` files preserve the original drafts. The build
now checks [SchnorrPhysical](../SchnorrPhysical.lean) and
[SchnorrFrontendSplice](../SchnorrFrontendSplice.lean). The final
verifier is included in `byte_forgery_or_witness`. The
[wire budget](../SchnorrWireBudget.lean) accounts for the fresh-cell
statistical loss through the memoized game.

Next, relate the memoized game to `P521Signature.runWithSigningOracle`
on the augmented adversary, including challenge completion and message
freshness. Account for the nonzero-key distribution before applying
the typed EUF-CMA bound.

The checked pieces do not yet give a single end-to-end theorem. They do
not cover malicious-co-signer MuSig2 security or multiple hardened
HD-child exposures.
