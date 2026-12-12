# Ideal-oracle proofs for libp521

Run `cd lean-vcv && lake build Security`. This workspace pins Lean 4.36.0
and [VCVio](https://github.com/Verified-zkEVM/VCVio/tree/a67dc14a18c8fb0327b8d23d7207652d5f318c29).
It builds the shared source in [lean](../lean) under that toolchain,
without changing the separate arithmetic and Go proof workspaces. A cold
build needs Mathlib and other dependencies; `lake exe cache get` can
pre-fetch the Mathlib cache. [Security.lean](Security.lean) rejects
dependencies on axioms other than `propext`, `Classical.choice` and
`Quot.sound` for the listed results.

These proofs **do not establish security of SHAKE256 or end-to-end
security of the Go protocols**. There are two distinct kinds of results:
a reduction in a normalized Schnorr game, and local facts about moving
the actual profile to ideal games. They are not yet composed.

## Schnorr with a sign-normalized nonce

[NormalizedSchnorr.lean](NormalizedSchnorr.lean) changes the commitment
in the textbook Schnorr protocol. For `R = r • g`, the codec supplies a
commitment `x` and a sign such that lifting `x` gives either `R` or `-R`.
The signer negates `r` in the second case. The challenge oracle is keyed
by the message and **encoded** commitment, not by the original point.

* `complete` checks the normalized response. `sound` reuses Schnorr
  extraction at the lifted point for two distinct accepting challenges.
* `hvzk` maps the ordinary simulator's transcript to the encoded one.
  When the point flips, **both** the challenge and the response flip.
  For fixed signer randomness, negation permutes the uniform challenges.
* `predictability` bounds any encoded commitment probability by `2/N`
  because its preimages are among the two signs of its lift. No
  injectivity of an x-coordinate on the whole group is assumed.
* `euf_cma` applies VCVio's Fiat–Shamir reduction. Given a finite scalar
  field of size `N`, a group on which scalar multiplication by the
  generator is bijective, and at most `qS` sign and `qH` hash queries,
  set `e = max(0, Adv - qS (qS + qH) 2/N)`. The reduction solves the
  discrete-log relation with probability at least
  `e max(0, e/(qH+1) - 1/N)`. This is a reduction, not a hardness proof.

Keys, nonces and challenges in that game are uniform over the full
field, including zero. The lift must handle the identity, for instance
with a reserved encoding. An instantiation for the actual curve must
connect the abstract codec to even lifts, model invalid encodings and
zero rejection, normalize the **key**, and bind the public key in the
challenge. It must also relate the typed oracle to raw SHAKE requests.
A fresh, independent scalar per signing query is not how repeated
secret nonce transcripts behave.

## Exact profile and local game changes

* [SecurityTranscript](../lean/SecurityTranscript.lean): `query_inj`
  separates labels, requested output lengths and lists of inputs for a
  fixed profile ID when lengths fit unsigned 64-bit fields. This is
  about the inputs to `expand`, not collision freedom of its outputs.
* [WideScalar](../lean/WideScalar.lean): the 98-byte encoding and the
  integers below `M = 256^98` are in bijection. `wide_hits` counts the
  full periods plus the remainder for any Boolean event after reduction
  modulo the actual order `n`. `wide_bias` bounds the probability gap
  from uniform by `(M % n)/M < 2^-264` per fresh uniform draw. It does
  not treat a repeated query as independent.
* [SchnorrOracle](SchnorrOracle.lean): for a valid signing input, with a
  fixed mask/challenge profile and a nonce-only table, `run_fresh`
  replaces a miss at the actual masked-secret address by a uniform wide
  sample; `run_hit` and `run_replay` preserve a prior answer, even on
  rejection. [The signer lemma](../lean/SchnorrNonceROM.lean) uses
  `signChecked`, including the self-check. Bounding adaptive guesses of
  the hidden address, and composing the hop across queries, remain open.
* [MuSigOracle](MuSigOracle.lean) proves a two-draw hop for the actual
  `start` in either message mode when neither address was seen. It also
  proves replay and preservation for a different fresh input.
  [MuSigPrior](../lean/MuSigPrior.lean) bounds the number of 32-byte
  seeds hitting either address in a prior list of length `q` by `q`,
  for fixed other fields. This is not multi-party unforgeability or
  a proof of nonce-state management.
* [HDOracle](../lean/HDOracle.lean) proves the 98/64-byte split by a
  bijection even after conditioning on a tweak event. It separates
  public normal derivation from the hardened hidden-input condition.
  [HDSecurity](HDSecurity.lean) bounds the coupled master experiment's
  distinguishing gap by `q/N` for `N` distinct equal-width valid seeds,
  a uniform choice independent of the common setup, and at most `q`
  baseline probes. Reading this as a random-oracle game requires an
  ideal table and independent replacement with the same stream law.
  It is not an adaptive HD-tree or related-key exposure proof.
