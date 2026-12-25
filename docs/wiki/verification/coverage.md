# Go proof inventory

The active bodies use [packed points](../specs/packed.md).
The [draft 1 inventory](https://github.com/Roasbeef/libp521/blob/514e95eb571c7954e773dbfc6953d51299dde70a/docs/wiki/verification/coverage.md)
describes the earlier x-only protocols.

This inventory covers 158 of the 160 named functions and methods in the
library, including generated arithmetic. The other two, `curve.SharedPoint`
and [`PrivateKey.ECDH`](../../../ecdh.go), have no Goose body proof.
Goose translates the public wrapper and declares its internal helper. They call proven bodies (`parseScalar`, `parsePoint`, `mul`
and `packed`) and are tested against the standard library. Anonymous functions belong to their
enclosing declarations. The generator, tests and benchmark module are
outside this count. The generated [curve initializer](../../../lean-goose/Initialize.lean),
[key package initializers](../../../lean-goose/KeyInit.lean)
and [MuSig2 initializer](../../../lean-goose/SessionInit.lean)
have separate proofs conditional on the external SHA-3 package
initializer and contribute no named Go declarations to the count.

The [replay procedure](overview.md#replay) regenerates the
[curve](../../../lean-goose/Code/github_com/roasbeef/libp521/internal/curve.lean),
[root key](../../../lean-goose/Code/github_com/roasbeef/libp521.lean),
[Schnorr](../../../lean-goose/Code/github_com/roasbeef/libp521/schnorr.lean),
[MuSig2](../../../lean-goose/Code/github_com/roasbeef/libp521/schnorr/musig2.lean)
and [HD](../../../lean-goose/Code/github_com/roasbeef/libp521/bip32.lean)
snapshots. The [axiom audit](../../../lean-goose/Audit.lean) checks
the named theorems. It cannot discharge hypotheses in their statements.
See the [proof boundaries](overview.md#which-go-functions-have-proofs)
for the assumptions and input ranges behind the entries below.

## How the results connect

These links follow the results of the body proofs into the protocol
models. The Goose and mathlib builds check separate implications over
shared definitions. The body count stays the same.

| Operation | Go result | Model or session theorem |
| --- | --- | --- |
| Seed and private path | [Constructor](../../../lean-goose/MasterWire.lean) and [child calls](../../../lean-goose/ChildCalls.lean) | [`master_walk`](../../../lean/MasterWalk.lean) |
| HD master | [`wp_master_trace`](../../../lean-goose/MasterWire.lean) | [`master_exact` and `master_path`](../../../lean/MasterExact.lean) |
| HD master with a fresh independent prefix | [Constructor trace](../../../lean-goose/MasterWire.lean) | [`master_wire_gap`](../../../lean-vcv/MasterExposure.lean) bounds tests of the encoded result, including rejection. |
| Derive calls | [`wp_private_step` and `wp_public_step`](../../../lean-goose/ChildCalls.lean) | [`private_ready` and `public_ready`](../../../lean/HDWidth.lean) |
| Hardened sibling replies | [Private child trace](../../../lean-goose/HDWire.lean) | [`child_reply` and `wire_hardened`](../../../lean-vcv/SiblingWire.lean) include rejection in the serialized sibling game. |
| Paths below an exposed hardened child | [Private steps](../../../lean-goose/ChildCalls.lean) | [`walkLog_trace` and `shared_tree`](../../../lean-vcv/TreeExposure.lean) connect a traced suffix to the logged walk and bound the ideal experiment under one master. |
| Private child | [`private_child_trace`](../../../lean-goose/HDWire.lean) | [`privateTrace_exact`](../../../lean/HDExact.lean) |
| Watch-only account key | [`wp_neuter`](../../../lean-goose/NodePublic.lean) and [`normal_input`](../../../lean-goose/HDWire.lean) | [`account_key` and `watch_account`](../../../lean/AccountKey.lean) |
| Normal branch after a private prefix | [Private and public traces](../../../lean-goose/ChildCalls.lean) | [`account_branches`](../../../lean/AccountPath.lean) |
| Watch-only inputs | [`wp_public_step`](../../../lean-goose/ChildCalls.lean) | [`public_bytes` and `public_walk_bytes`](../../../lean/PublicAll.lean) |
| Public child | [`public_child_trace`](../../../lean-goose/PublicWire.lean) | [`publicTrace_exact`](../../../lean/PublicExact.lean) |
| Public Schnorr signing | [`wp_public_sign_trace`](../../../lean-goose/SchnorrResult.lean) | [`trace_checked`](../../../lean/DraftVerify.lean) |
| Public Schnorr verification | [`wp_public_accepts`](../../../lean-goose/SchnorrResult.lean) | [`verify_iff`](../../../lean/DraftVerify.lean) and [`Triple.accepts_correct`](../../../lean/PointBridge.lean) |
| Schnorr signing | [`signResult_trace`](../../../lean-goose/SignWire.lean) | [`signTrace_exact`](../../../lean/SignExact.lean) |
| Batch preparation | [`prepareRow_exact`](../../../lean-goose/RowWire.lean) | [`prepare_exact`](../../../lean/RowExact.lean) |
| Ordered batch inputs | [`ordered_batch`](../../../lean-goose/BatchOrder.lean) | [`ordered_result`](../../../lean/DraftBatch.lean) |
| Arbitrary wire list with a failing signature | [Reader trace](../../../lean-goose/BatchReturn.lean) | [`wire_bound`](../../../lean/WireCount.lean) |
| Fixed prepared batch with a failing signature | [Reader trace](../../../lean-goose/BatchReturn.lean) | [`draft_bound`](../../../lean/DraftCount.lean) counts Boolean and accepting results in the draft |
| Successful byte draws | [`mask_exact` and `sample_exact`](../../../lean-goose/BatchOrder.lean) | [`assignment_count` and `byte_bound`](../../../lean/BatchMask.lean) |
| Invalid batch, successful sampling | [`ordered_batch`](../../../lean-goose/BatchOrder.lean) | [`ordered_bound`](../../../lean/BatchBound.lean) |
| At most one failed signature | [`ordered_batch`](../../../lean-goose/BatchOrder.lean) | [`single_failure`](../../../lean/BatchSingle.lean) and [`trace_single`](../../../lean/WireCount.lean) for reader traces returning a Boolean |
| All exits for two or more batch items | [`wp_batch_return`](../../../lean-goose/BatchReturn.lean) | [`many_exact`](../../../lean/BatchOutcomeExact.lean) for wire inputs |
| Completed batch draws | [`successful_batch`](../../../lean-goose/WeightWire.lean) | [`prepared_batch_exact`](../../../lean/WeightExact.lean) |
| Draft registration and replay | [Successful session trace](../../../lean-goose/SessionWire.lean) | [`register_rejected` in the draft and `registered_session` for successful traces](../../../lean/Registration.lean) |
| Session construction | [`context_roster`](../../../lean-goose/ContextRoster.lean) | [`new_round_roster`](../../../lean-goose/OpenRound.lean) |
| Matched signer nonce generation | [`start_trace`](../../../lean-goose/StartWire.lean) | [`start_exact` and `start_finish`](../../../lean/DraftStart.lean) |
| Nonce registration | [`wp_register_pending`](../../../lean-goose/PendingRegister.lean) | [`NonceRoster.next_empty`](../../../lean-goose/Roster.lean) |
| Message-bound signing | [`wp_sign_pending`](../../../lean-goose/PendingSign.lean) | [`wp_bound_mismatch`](../../../lean-goose/PendingNonce.lean) |
| Local response | [`finish_trace`](../../../lean-goose/FinishWire.lean) | [`finish_exact`](../../../lean/FinishExact.lean) |
| Share verification | [`checked_share_points`](../../../lean-goose/ShareWire.lean) | [`decoded_share`](../../../lean/ShareExact.lean) |
| MuSig2 signing and collection with a full nonce roster | [`wp_session_sign`, `wp_session_submit`, `wp_session_final`](../../../lean-goose/SessionCalls.lean) | [Session trace](../../../lean/SessionModel.lean) |
| Incomplete signing, late registration and retries through copies | [`wp_abort_incomplete`, `wp_abort_register`, `wp_abort_retry`, `wp_signed_retry`](../../../lean-goose/AbortedRound.lean) | [`abort_alias`, `wp_abort_submit`, `wp_abort_final`](../../../lean-goose/AbortedRound.lean) |
| Successful MuSig2 session results | [`session_trace`](../../../lean-goose/SessionWire.lean) | [`session_exact`](../../../lean/SessionExact.lean) |
| MuSig2 local nonce and share | [Start trace](../../../lean-goose/StartWire.lean) and [session trace](../../../lean-goose/SessionWire.lean) | [`rejected_start` and `session_replay`](../../../lean-vcv/MuSigReplayTrace.lean) use the same deterministic steps as [`play_replay`](../../../lean-vcv/MuSigReplay.lean), with different expansion profiles. |
| MuSig2 nonce game support | [Start](../../../lean-goose/StartWire.lean) and [SHAKE256 session trace](../../../lean-goose/SessionCalls.lean) | [`session_support` and rejection lemmas](../../../lean-vcv/MuSigReach.lean) realize matching local commands from an agreeing cache. |
| Public MuSig2 handle history | [Local session trace](../../../lean-goose/SessionWire.lean) | [`session_authorized`](../../../lean-vcv/MuSigHistory.lean) adds the local pair and share to a compatible history and leaves a spent slot. |
| Selected share from a successful MuSig2 session | [Session trace](../../../lean-goose/SessionWire.lean) | [`Transcript.replay`](../../../lean-vcv/MuSigSession.lean) links each in-range slot to the public share equation. |
| Successful MuSig2 combination | [`combined_inputs`](../../../lean-goose/Admission.lean) | [`combined_result`](../../../lean/DraftInputs.lean) |
| Ordered MuSig2 inputs | [`ordered_round`](../../../lean-goose/OriginalRound.lean) | [`original_combination`](../../../lean/DraftInputs.lean) |
| Checked MuSig2 round | [`checked_round`](../../../lean-goose/CheckedRound.lean) | [`checked_round_accepted`](../../../lean/RoundExact.lean) |
| Cached signature | [`terminal_collection`](../../../lean-goose/CachedSignature.lean) | [`wp_final_checked`](../../../lean-goose/CachedSignature.lean) |
| Signing through collection | [`wp_start_collection`](../../../lean-goose/Collection.lean) | [`wp_submit_collection`](../../../lean-goose/Collection.lean) |
| Share collection | [`wp_collect_roster`](../../../lean-goose/CollectRoster.lean) | [`ShareRoster.full`](../../../lean-goose/ShareRoster.lean) |

## internal/curve

### [adaptor.go](../../../internal/curve/adaptor.go)

The five internal proofs follow the [packed adaptor protocol](../specs/packed.md#adaptor-signatures).
They give byte and projective postconditions. The connection to the
[abstract group equations](../../../lean/AdaptorGroup.lean) remains
separate. These proofs use the same array comparison and slice conversion
premises as Schnorr. The profile methods also assume expansion and
curve initialization.

- [`wp_preSign`](../../../lean-goose/PreSign.lean) follows the dedicated nonce transcript, completion of the response and the self-check.
- [`wp_preVerify`](../../../lean-goose/PreVerify.lean) checks the three full points, rejects infinity for $R-T$ and compares the two sides of the equation.
- [`wp_adapt`](../../../lean-goose/Adapt.lean) preserves the packed nonce and adds the nonzero scalar modulo $n$.
- [`wp_adaptVerified`](../../../lean-goose/AdaptVerified.lean) checks the adaptor point, rejects $R=T$ and verifies the completed signature.
- [`wp_Extract`](../../../lean-goose/Extract.lean) checks both responses and the common nonce before testing the recovered scalar against the supplied point.

### [base.go](../../../internal/curve/base.go)

- `signedDigit` has [`wp_signedDigit`](../../../lean-goose/SignedDigit.lean).
- `lookupBase` has [`wp_lookupBase` and `wp_signed_row`](../../../lean-goose/Lookup.lean).
- `buildRows` has [`wp_buildRows`](../../../lean-goose/BuildRows.lean).
- `mulBase` has [`wp_mulBase`](../../../lean-goose/MulBase.lean) for a share of the table and [`wp_mulBase_ready`](../../../lean-goose/Initialize.lean) after curve initialization.

### [batch.go](../../../internal/curve/batch.go)

- `Profile.PrepareEquation` has [`wp_prepareEquation`](../../../lean-goose/Prepare.lean) under field equality, slice conversion and expansion.
- `multiScalarNonConst` has [`wp_multiScalar`](../../../lean-goose/MultiScalar.lean) for canonical terms under field equality.
- [`wp_checkBatch`](../../../lean-goose/WeightedRows.lean) covers `CheckBatchNonConst` for prepared equations and 66-byte weights under array equality and the allocation bound.

### [encoding.go](../../../internal/curve/encoding.go)

- `SigningGroup.Key` has [`wp_group_key`](../../../lean-goose/Parameters.lean).
- `ValidScalar` has [`wp_ValidScalar`](../../../lean-goose/ParseScalar.lean) conditional on array equality.
- `AddScalars` has [`wp_AddScalars`](../../../lean-goose/ParseScalar.lean) conditional on array equality.
- `PublicKey` has [`wp_PublicKey`](../../../lean-goose/PublicKey.lean) conditional on field and scalar array equality after curve initialization.
- `SigningGroup.Bind` has [`wp_bind_message`](../../../lean-goose/BindMessage.lean) for a readable message slice.
- `Pack`, `Unpack`, `point.packed`, `parsePacked` and `ValidPacked` have [packing and decoding proofs](../../../lean-goose/PackedPoint.lean). `unpacked_values` isolates the high bit and preserves the other 527 bits.
- `ValidPoint` and `ValidSignature` have [`wp_ValidPoint`](../../../lean-goose/ParsePoint.lean) and [`wp_ValidSignature`](../../../lean-goose/PackedPoint.lean) conditional on array equality and slice conversion.
- `AddGenerator` has [`wp_addGenerator`](../../../lean-goose/AddGenerator.lean) conditional on array equality and slice conversion.
- `MaskedScalar` has [`wp_MaskedScalar`](../../../lean-goose/Wide.lean) for the canonical bytes used by HD derivation.
- `ReduceWide` has [`wp_ReduceWide`](../../../lean-goose/Wide.lean).

### [expand.go](../../../internal/curve/expand.go)

- `maskedScalar` has [`wp_maskedScalar`](../../../lean-goose/Wide.lean) for the low 521 bits of every 66-byte draw, including the conditional subtraction.
- `reduceWide` has [`wp_reduceWide`](../../../lean-goose/Wide.lean) for every 66-byte draw. The seven high bits contribute a multiple of $2^{521}-n$.
- `frame` has [`wp_frame`](../../../lean-goose/Frame.lean) for a destination with owned capacity and a separately readable field.
- `Profile.Expand` has [`wp_expand`](../../../lean-goose/Expand.lean) for a nonnegative output size, conditional on the expansion callback contract.
- `Profile.hashScalar` has [`wp_hashScalar`](../../../lean-goose/HashScalar.lean) conditional on the expansion callback and slice conversion.
- `ShakeProfile` has [`wp_shakeProfile`](../../../lean-goose/Initialize.lean) for the profile label and function selection.

### [field.go](../../../internal/curve/field.go)

- `prime` has [`wp_prime`](../../../lean-goose/Parameters.lean).
- `correction` has [`wp_correction`](../../../lean-goose/Correction.lean).
- `mac` has [`wp_mac`](../../../lean-goose/Mac.lean).
- `field.squares` has [`wp_field_squares`](../../../lean-goose/Squares.lean).
- `field.inverse` has [`wp_field_inverse`](../../../lean-goose/Inverse.lean).
- `field.bytes` has [`wp_field_bytes`](../../../lean-goose/Encode.lean).
- `decode` has [`wp_decode`](../../../lean-goose/DecodeLoop.lean) conditional on array equality.

### [mont.go](../../../internal/curve/mont.go)

- `power521` has [`wp_power521`](../../../lean-goose/ScalarMul.lean) for the gap $2^{521}-n$.
- `power1152` has [`wp_power1152`](../../../lean-goose/ScalarMul.lean) for the squared Montgomery radix.
- `mont` has [`wp_mont`](../../../lean-goose/ScalarMul.lean) for a reduced first operand and any nine-word multiplier.

### MuSig2 reservations and additive tweaks

- [`wp_applyTweak`](../../../lean-goose/Group.lean) checks one step of `SigningGroup.ApplyTweak`, including canonical decoding, infinity rejection, point addition, unchanged weights and modular accumulation. It uses field equality and fixed-width slice conversion.
- [`combined_tweaked_signature`](../../../lean-goose/ShareWire.lean) relates the successful output to the checked shares and one correction. The existing full session trace covers the untweaked reader path.
- [`wp_sign_once`](../../../lean-goose/NonceGen.lean) factors the signing closure out of `wp_start_nonces` so both nonce paths use the same contract. `wp_claim_spent` covers a spent flag.
- [`wp_reserve` and `wp_reservation_public`](../../../lean-goose/Reservation.lean) cover `Profile.Reserve` and `Reservation.Public`. They relate the early draws to packed commitments and give ownership of the flag and scalar cells. `wp_gen_nonces_missing` and `wp_gen_nonces` check `GenNonces` with the reader, expansion, comparison and slice premises, including reader failure.
- `wp_claim_nil` rejects a missing reservation. `wp_claim_first` proves that the first claim clears both stored scalars on success and rejection. The supplied scalar must be canonical and nonzero and the slot must contain the stored key. Establishing that the scalar belongs to that key requires the caller's invariant.
- `wp_claim_shared` uses the [atomic guard](../../../lean-goose/NonceGuard.lean). Only one claimant can receive the cleared cells, by `reservation_exclusive`. `wp_reserved_public_nonce` checks the public 132 bytes separately. The shared invariant owns the public field, so these contracts do not compose a concurrent public read with a claim.
- `wp_pre_generated_nonce` checks `WithPreGeneratedNonce`, including nil and repeated options. `wp_with_tweaks` checks `WithTweaks` appending in order with separate source and destination ownership. The reserved `NewSession` path, the `NewContext` tweak loop and end-to-end composition with the signing round remain open.

### [musig.go](../../../internal/curve/musig.go)

- `partial` has [`wp_partial`](../../../lean-goose/Partial.lean) for canonical scalar inputs.
- `SigningGroup.checkPartial` has [`wp_checkPartial`](../../../lean-goose/CheckPartial.lean) for an index present in both rosters, canonical scalars and packed points. Parsing depends on array equality and 66-byte slice conversion.
- `SigningGroup.session` has [`wp_session`](../../../lean-goose/SigningRound.lean) for fixed-width nonce pairs, conditional on expansion, field equality and fixed-width slice conversion.
- `SigningGroup.Combine` has [`wp_combine`](../../../lean-goose/Combine.lean) for aligned key and canonical weight lists and fixed-width inputs with a canonical accumulated tweak. The round and verifier require expansion, array equality and slice conversion.
- [`wp_group`](../../../lean-goose/Group.lean) follows `Profile.Group` from duplicate detection through the original weights under array equality, expansion and slice conversion.
- `SigningGroup.Start` has two conditional proofs. [`wp_start_rejected`](../../../lean-goose/Start.lean) covers invalid scalars, invalid indices and roster key mismatches under array equality and 66-byte slice conversion. [`wp_start_nonces`](../../../lean-goose/NonceGen.lean) covers both transcripts, compression failure and the returned nonce pair for matching signers under the expansion, equality and slice conversion premises. Its `NonceCalls` postcondition covers the first call with an in-range canonical weight, fixed-width pairs and exclusive flag ownership, plus rejection of later calls. Concurrent closure execution remains open. The [atomic exchange proofs](../../../lean-goose/NonceGuard.lean) cover the flag operation separately. They add no library bodies to the count.

### [point.go](../../../internal/curve/point.go)

- `infinity` has [`wp_infinity`](../../../lean-goose/Parameters.lean).
- `basePoint` has [`wp_basePoint`](../../../lean-goose/Parameters.lean).
- `curveB` has [`wp_curveB`](../../../lean-goose/Parameters.lean).
- `point.isInfinity` has [`wp_isInfinity`](../../../lean-goose/Parameters.lean) conditional on array equality.
- `point.neg` has [`wp_point_neg`](../../../lean-goose/PointOps.lean).
- `field.triple` has [`wp_field_triple`](../../../lean-goose/PointOps.lean).
- `point.choose` has [`wp_point_choose`](../../../lean-goose/PointChoose.lean).
- `point.affine` has [`wp_point_affine`](../../../lean-goose/Inverse.lean).
- `point.add` has [`wp_point_add`](../../../lean-goose/PointAdd.lean).
- `point.double` has [`wp_point_double`](../../../lean-goose/PointAdd.lean).
- `finish` has [`wp_finish`](../../../lean-goose/PointAdd.lean) for six distinct canonical inputs and either public operation.
- `lookup` has [`wp_lookup`](../../../lean-goose/Lookup.lean).
- `point.mul` has [`wp_point_mul`](../../../lean-goose/PointMul.lean).
- `point.equal` has [`wp_point_equal`](../../../lean-goose/PointEqual.lean) conditional on array equality.
- `lift` has [`wp_lift`](../../../lean-goose/Lift.lean) conditional on array equality.
- `point.compressed` has [`wp_compressed`](../../../lean-goose/Compressed.lean) conditional on array equality.
- `parsePoint` has [`wp_parsePoint`](../../../lean-goose/ParsePoint.lean) conditional on field equality and slice conversion.

### [tangent.go](../../../internal/curve/tangent.go)

- `point.fourDoubles` has [`wp_point_fourDoubles`](../../../lean-goose/TangentBody.lean), including [left-operand reuse](../../../lean-goose/TangentAlias.lean). [`fourDoubles_correct`](../../../lean/Tangent.lean) checks the group operation for a represented point with reduced Z.

### [product_generated.go](../../../internal/curve/product_generated.go)

- `field.add` has [`wp_field_add`](../../../lean-goose/FieldAdd.lean).
- `field.addTo` has [`wp_field_addTo`](../../../lean-goose/FieldAdd.lean) for readable inputs with a writable destination after the last read.
- `field.sub` has [`wp_field_sub`](../../../lean-goose/FieldSub.lean).
- `field.subTo` has [`wp_field_subTo`](../../../lean-goose/FieldSub.lean) for readable inputs with a writable destination after the last read.
- `reduce` has [`wp_reduce`](../../../lean-goose/Reduce.lean).
- `field.mul` has [`wp_field_mul`](../../../lean-goose/FieldMul.lean).
- `field.mulTo` has [`wp_field_mulTo`](../../../lean-goose/FieldMul.lean) for separate input and destination arrays.
- `field.square` has [`wp_field_square`](../../../lean-goose/FieldSquare.lean).
- `field.squareTo` has [`wp_field_squareTo`](../../../lean-goose/FieldSquare.lean) for separate input and destination arrays.

### [scalar.go](../../../internal/curve/scalar.go)

- `order` has [`wp_order`](../../../lean-goose/Parameters.lean).
- `chooseWord` has [`wp_chooseWord`](../../../lean-goose/Correction.lean).
- `scalar.bit` has [`wp_scalar_bit`](../../../lean-goose/ScalarBit.lean).
- `scalar.minus` has [`wp_scalar_minus`](../../../lean-goose/ScalarOps.lean).
- `scalar.choose` has [`wp_scalar_choose`](../../../lean-goose/ScalarOps.lean).
- `scalar.add` has [`wp_scalar_add`](../../../lean-goose/ScalarOps.lean).
- `scalar.neg` has [`wp_scalar_neg`](../../../lean-goose/ScalarOps.lean).
- `scalar.mul` has [`wp_scalar_mul`](../../../lean-goose/ScalarMul.lean).
- `scalar.bytes` has [`wp_scalar_bytes`](../../../lean-goose/Encode.lean).
- `parseScalar` has [`wp_parseScalar`](../../../lean-goose/ParseScalar.lean) conditional on array equality.

### [schnorr.go](../../../internal/curve/schnorr.go)

- `signingKey` has [`wp_signingKey`](../../../lean-goose/EvenKey.lean) for nine limbs after curve initialization, with slice conversion and field equality.
- `signature` has [`wp_signature`](../../../lean-goose/Signature.lean) for a 66-byte packed nonce and nine response words.
- `decodeChallenge` has [`wp_decodeChallenge`](../../../lean-goose/Wide.lean) for the four little-endian limbs of the big-endian 32-byte digest.
- `point.mulChallenge` has [`wp_point_mulChallenge`](../../../lean-goose/PointMul.lean) for a challenge below $2^{256}$. Weighted products still use the full-width path.
- `Profile.challenge` has [`wp_challenge`](../../../lean-goose/Challenge.lean) conditional on expansion and slice conversion.
- `Profile.Verify` has [`wp_verify`](../../../lean-goose/Verify.lean) conditional on array equality, slice conversion and expansion. The same file lifts `point.neg` to projective triples with `wp_negativeTriple`.
- `Profile.Sign` has [`wp_profile_sign`](../../../lean-goose/Sign.lean) under expansion, array equality and slice conversion.

## bip32

### [extendedkey.go](../../../bip32/extendedkey.go)

- `ExtendedKey.ChainCode` has [`wp_chainCode_nil` and `wp_chainCode`](../../../lean-goose/ChainCode.lean).
- `ExtendedKey.IsPrivate` has [`wp_isPrivate`](../../../lean-goose/NodeKind.lean) conditional on Go equality for `[67]byte`, with separate proofs for nil receivers.
- `privateKey` has [`wp_privateKey_zero` and `wp_privateKey`](../../../lean-goose/PrivateNode.lean) conditional on Go equality for `[66]byte`. The same file proves `wp_isPrivate_constructed` under the `[67]byte` premise.
- `NewMaster` has [`wp_newMaster`](../../../lean-goose/Master.lean) conditional on expansion, slice conversion and array equality. [`wp_newMaster_bad_length`](../../../lean-goose/PrivateNode.lean) covers both length errors.
- `split` has [`wp_split`](../../../lean-goose/Split.lean) conditional on the expansion callback and slice conversion.
- `ExtendedKey.publicKey`, `ExtendedKey.Neuter`, `ExtendedKey.ECPrivKey` and `ExtendedKey.ECPubKey` have [`wp_node_public`, `wp_neuter`, `wp_ecPrivKey` and `wp_ecPubKey`](../../../lean-goose/NodePublic.lean) conditional on array equality and slice conversion. Each has a separate nil receiver proof.
- `ExtendedKey.Derive` has [five branch proofs](../../../lean-goose/Derive.lean) under expansion, array equality and slice conversion. [ChildIndex.lean](../../../lean-goose/ChildIndex.lean) proves the four-byte index encoding.

## Root key package

### [keys.go](../../../keys.go)

- `ParsePacked` has [`wp_parsePackedKey`](../../../lean-goose/ParseKeys.lean) with a separate length error proof. `PublicKey.SerializePacked` has [`wp_serialize_packed`](../../../lean-goose/XOnly.lean) and a nil receiver proof.
- `PrivateKey.Serialize` has [`wp_private_bytes`](../../../lean-goose/KeyBytes.lean).
- `PublicKey.SerializeCompressed` has [`wp_public_bytes`](../../../lean-goose/KeyBytes.lean).
- `PrivateKey.PubKey` has [`wp_pubKey`](../../../lean-goose/KeyMethods.lean) conditional on Go equality for field and scalar arrays, with separate proofs for nil receivers.
- `PublicKey.IsEqual` has [`wp_public_equal`](../../../lean-goose/KeyMethods.lean) conditional on Go equality for `[67]byte`, with separate proofs for nil receivers and arguments.
- `ParsePrivateKey` and `ParsePubKey` have [`wp_parsePrivate` and `wp_parsePublic`](../../../lean-goose/ParseKeys.lean). Both require array equality and slice conversion at the expected length. The separate length error proofs need neither.
- `PrivKeyFromBytes` has [`wp_key_pair_length` and `wp_key_pair`](../../../lean-goose/KeyPair.lean). The latter uses the initialized table, array equality and slice conversion.
- `NewPrivateKey` has [`wp_new_private_nil` and `wp_new_private`](../../../lean-goose/NewPrivateKey.lean) under the reader contract, array equality and slice conversion.

## schnorr

### [batch.go](../../../schnorr/batch.go)

- [`BatchVerify`](../../../lean-goose/PublicBatch.lean) has empty, singleton and multi-item proofs. The last assumes separate item ownership, a bounded batch, reader and expansion contracts, array equality and slice conversion.

### [presignature.go](../../../schnorr/presignature.go)

The seven public contracts use the [internal proofs](#adaptorgo).
The serializers distinguish an absent key from a valid point whose
packed bytes are all zero. The verification and checked completion contracts allow
the signing and adaptor public keys to share storage.

- [`wp_parsePreSignature_length` and `wp_parsePreSignature`](../../../lean-goose/PreSignatureBytes.lean) reject the wrong length, invalid packed nonces and responses at least $n$. The parser leaves the equation to the verifier.
- [`wp_preSignature_bytes`](../../../lean-goose/PreSignatureBytes.lean) returns a copy of all 132 bytes.
- [`wp_public_preSign`](../../../lean-goose/PrePublic.lean) checks for missing inputs, applies options satisfying `setsAux` in order and returns the internal result or the corresponding error.
- [`wp_public_preVerify`](../../../lean-goose/PrePublic.lean) returns false for a nil receiver or missing key. Otherwise it checks the packed equation with the supplied message.
- [`wp_adapt_public` and `wp_adapt_missing`](../../../lean-goose/AdaptPublic.lean) cover completion and nil inputs. Completion alone does not verify the signature.
- [`wp_public_adaptVerified`](../../../lean-goose/AdaptCheckedPublic.lean) checks both keys, the secret and the pre-signature before returning a verified signature or an error.
- [`wp_extract_public`](../../../lean-goose/AdaptPublic.lean) proves that a successful internal extraction produces a scalar accepted by the private key parser. `wp_extract_nil_adaptor` and `wp_extract_missing` cover missing inputs.

### [compact.go](../../../internal/curve/compact.go)

- [`wp_Compact` and `wp_ExpandSignature`](../../../lean-goose/CompactSignature.lean) follow the byte copies that combine and restore the first bytes of the point and scalar.
- [`compact_expand`](../../../lean-goose/CompactWire.lean) shows that encoding the components of a valid wire signature gives back the input. The [Lean codec](../../../lean/Compact.lean) also proves the converse on accepted expanded signatures.

### [signature.go](../../../schnorr/signature.go)

- `Signature.Serialize` has [`wp_signature_bytes`](../../../lean-goose/SignatureBytes.lean).
- `Signature.IsEqual` has [`wp_signature_equal`](../../../lean-goose/KeyMethods.lean) conditional on Go equality for `[132]byte`, with separate proofs for nil receivers and arguments.
- `SerializePubKey` has [`wp_serialize_x_nil` and `wp_serialize_x`](../../../lean-goose/XOnly.lean) for nil and readable keys with the slice conversion premise on the latter.
- `ParsePubKey` and `ParseSignature` have [`wp_parseX` and `wp_parseSignature`](../../../lean-goose/ParseKeys.lean) conditional on array equality and slice conversion. The separate length error proofs need neither.
- `Signature.Verify` has [`wp_public_verify`](../../../lean-goose/VerifyPublic.lean) conditional on expansion, slice conversion and array equality, with separate proofs for nil signatures and keys.
- `CustomNonce` has [`wp_customNonce`](../../../lean-goose/CustomNonce.lean) for the returned option and its repeated application.
- `Sign` has [`wp_sign_nil_key` and `wp_sign_public`](../../../lean-goose/SignPublic.lean) under the same premises as `Profile.Sign` for options satisfying the `CustomNonce` contract.

## schnorr/musig2

### [context.go](../../../schnorr/musig2/context.go)

- `WithKnownSigners` has [`wp_known_signers`](../../../lean-goose/SessionOptions.lean) for the captured slice header.
- `Context.NumRegisteredSigners` has [`wp_num_signers`](../../../lean-goose/SessionRead.lean).
- `Context.CombinedKey` has [`wp_combined_nil` and `wp_combined_key`](../../../lean-goose/ContextKeys.lean) for nil, empty and populated contexts under array equality and slice conversion.
- `Context.PubKey` has [`wp_context_key`](../../../lean-goose/ContextKeys.lean) for a valid signer with a finite product, under array equality.
- `Context.SigningKeys` has [`wp_signing_keys`](../../../lean-goose/ContextKeys.lean) for fixed-width keys under array equality and slice conversion.
- [`wp_newContext`](../../../lean-goose/NewContext.lean) follows `NewContext` through untweaked option selection, copying, optional sorting, signer lookup and aggregation under the documented ownership and primitive assumptions.

### [session.go](../../../schnorr/musig2/session.go)

- `WithMessage` and `WithNonceReader` have [`wp_with_message` and `wp_nonce_reader`](../../../lean-goose/SessionOptions.lean).
- `Session.PublicNonce` has [`wp_public_nonce`](../../../lean-goose/PublicNonce.lean) for an occupied local slot.
- `Session.NumRegisteredNonces`, `Session.peer` and `Session.FinalSig` have [`wp_num_nonces`, `wp_peer` and `wp_final_sig`](../../../lean-goose/SessionRead.lean). The same file proves `peer_bounds` and `peer_distinct`.
- `Session.Sign` has [`wp_sign_consumed`, `wp_sign_incomplete` and `wp_sign_ready`](../../../lean-goose/Consume.lean). For a valid slot, [`wp_sign_from_start`](../../../lean-goose/SignFromStart.lean) instantiates the relational proof with the returned `NonceCalls` contract, a canonical weight and fixed-width nonce pairs.
- `Session.RegisterPubNonce` has [`wp_register`](../../../lean-goose/Register.lean) under the count and ownership preconditions, array equality and slice conversion. It uses the [lookup proofs](../../../lean-goose/Search.lean) for the locally generated slice bodies.
- `PartialSignature.Encode` has [`wp_partial_encode`](../../../lean-goose/PartialIO.lean) under the caller's `WriteOnce` contract.
- `PartialSignature.Decode` has [`wp_partial_decode`](../../../lean-goose/PartialIO.lean) under Perennial's reader contract and field equality.
- [`Session.CombineSig`](../../../lean-goose/CombineSig.lean) has proofs for nil shares, closed rounds and collection with an available slot. The last case assumes a readable weighted roster, expansion, array equality and slice conversion.
- [`wp_newSession`](../../../lean-goose/NewSession.lean) covers reader-based `Context.NewSession` under the option, reader, expansion, equality and conversion contracts. It requires equal roster lengths and an empty initial group message.
