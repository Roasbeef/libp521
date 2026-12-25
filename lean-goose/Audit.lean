import Reservation
import PreSignatureBytes
import PrePublic
import AdaptPublic
import AdaptCheckedPublic
import PreSign
import AdaptVerified
import Extract
import PointOps
import PublicKey
import PointMul
import Reduce
import Inverse
import BuildRows
import ScalarMul
import ParseScalar
import Initialize
import KeyMethods
import PrivateNode
import Expand
import BindMessage
import Partial
import EvenKey
import Signature
import XOnly
import Split
import ParsePoint
import Challenge
import KeyPair
import Verify
import VerifyPublic
import NodePublic
import Master
import CustomNonce
import SessionRead
import SessionOptions
import PublicNonce
import SessionInit
import Consume
import SignFromStart
import ContextKeys
import PartialIO
import NewPrivateKey
import SignPublic
import SignWire
import SchnorrResult
import Roster
import CollectRoster
import PendingRegister
import PendingSign
import PendingNonce
import ShareWire
import CheckedRound
import CachedSignature
import Collection
import FinishWire
import NewSession
import NewContext
import Group
import PublicBatch
import WeightWire
import BatchOrder
import BatchReturn
import OriginalRound
import Admission
import StartWire
import SessionWire
import SessionCalls
import AbortedRound
import WeightedRows
import MultiScalar
import Scan
import CombineSig
import ChildIndex
import Derive
import HDWire
import MasterWire
import PublicWire
import ChildCalls
import Prepare
import RowWire
import NonceGuard
import Start
import NonceGen
import CheckPartial
import SigningRound
import Combine
import Register
import Lean

open Lean Elab Command in
run_cmd do
  for name in [``Perennial.wp_slice_index, ``Perennial.wp_slice_contains,
      ``Perennial.wp_register,
      ``Perennial.wp_nonce_swap, ``Perennial.wp_nonce_swap_owned,
      ``Perennial.nonce_guard_init, ``Perennial.wp_claim_nonce,
      ``Perennial.wp_sign_once, ``Perennial.wp_reserve,
      ``Perennial.wp_claim_nil, ``Perennial.wp_reservation_public,
      ``Perennial.wp_claim_first, ``Perennial.wp_claim_shared,
      ``Perennial.reservation_exclusive,
      ``Perennial.wp_with_tweaks, ``Perennial.wp_pre_generated_nonce,
      ``Perennial.wp_reserved_public_nonce, ``Perennial.wp_gen_nonces_missing,
      ``Perennial.wp_gen_nonces,
      ``Perennial.wp_start_rejected,
      ``Perennial.wp_start_nonces, ``Perennial.wp_checkPartial,
      ``Perennial.wp_readPoint, ``Perennial.wp_session,
      ``Perennial.wp_check_entry, ``Perennial.round_canonical, ``Perennial.wp_combine,
      ``Perennial.wp_musig_init, ``Perennial.wp_sign_consumed,
      ``Perennial.wp_sign_incomplete, ``Perennial.wp_sign_ready,
      ``Perennial.wp_sign_relation, ``Perennial.wp_sign_from_start,
      ``Perennial.wp_new_private_nil, ``Perennial.wp_new_private,
      ``Perennial.packedWidth, ``Perennial.wp_profile_sign,
      ``Perennial.wp_sign_nil_key, ``Perennial.wp_sign_public, ``Perennial.signResult_trace,
      ``Perennial.wp_public_sign_trace, ``Perennial.wp_public_accepts,
      ``Perennial.private_child_trace, ``Perennial.normal_input,
      ``Perennial.public_child_trace, ``Perennial.public_parent_input,
      ``Perennial.BatchInput.packedKeyLen, ``Perennial.prepareRow_exact,
      ``Perennial.rawEquation_eq, ``Perennial.weighted_trace, ``Perennial.valid_draws,
      ``Perennial.prepared_at, ``Perennial.successful_batch,
      ``Perennial.mask_exact, ``Perennial.sample_exact, ``Perennial.samples_exact,
      ``Perennial.batch_return, ``Perennial.wp_batch_return,
      ``Perennial.ordered_batch, ``Perennial.ordered_round,
      ``Perennial.distinct_keys_wire, ``Perennial.distinct_pairs_wire,
      ``Perennial.combined_inputs, ``Perennial.start_trace,
      ``Perennial.round_agreement, ``Perennial.session_trace,
      ``Perennial.open_session_source, ``Perennial.wp_session_sign,
      ``Perennial.wp_session_submit, ``Perennial.wp_session_final,
      ``Perennial.abort_alias, ``Perennial.wp_abort_incomplete,
      ``Perennial.wp_abort_retry, ``Perennial.wp_abort_submit,
      ``Perennial.wp_abort_final, ``Perennial.wp_signed_retry,
      ``Perennial.wp_abort_register,
      ``Perennial.roster_from_session,
      ``Perennial.NonceRoster.register_wire,
      ``Perennial.NonceRoster.full,
      ``Perennial.NonceRoster.sign_inputs,
      ``Perennial.NonceRoster.next_empty, ``Perennial.wp_pending_nonce,
      ``Perennial.wp_bound_mismatch,
      ``Perennial.signed_roster, ``Perennial.ShareRoster.submit,
      ``Perennial.ShareRoster.full, ``Perennial.ShareRoster.collected,
      ``Perennial.freeze_roster, ``Perennial.wp_sign_roster, ``Perennial.wp_collect_roster,
      ``Perennial.weights_canonical, ``Perennial.group_roster, ``Perennial.context_roster,
      ``Perennial.signer_weight, ``Perennial.new_round_roster,
      ``Perennial.wp_register_pending, ``Perennial.wp_sign_pending,
      ``Perennial.split_candidate, ``Perennial.decoded_iff, ``Perennial.partial_equation_iff,
      ``Perennial.wp_applyTweak, ``Perennial.wp_claim_spent,
      ``Perennial.combined_tweaked_signature,
      ``Perennial.checked_share_points, ``Perennial.combined_signature,
      ``Perennial.packed_bytes, ``Perennial.round_trace, ``Perennial.nonce_folds,
      ``Perennial.ready_signer, ``Perennial.checked_round,
      ``Perennial.combine_canonical, ``Perennial.terminal_collection,
      ``Perennial.wp_final_checked,
      ``Perennial.wp_start_collection, ``Perennial.wp_submit_collection,
      ``Perennial.NonceRoster.fresh_iff, ``Perennial.local_check_iff, ``Perennial.finish_trace,
      ``Perennial.wp_newSession,
      ``Perennial.rosterOrder,
      ``Perennial.wp_newContext,
      ``Perennial.wp_group,
      ``Perennial.wp_batch_empty,
      ``Perennial.wp_batch_one,
      ``Perennial.wp_batch_many,
      ``Perennial.wp_checkBatch,
      ``Perennial.windowValue,
      ``Perennial.wp_multiScalar, ``Perennial.scanTerms_eq,
      ``Perennial.wp_combineSig_nil,
      ``Perennial.wp_combineSig_closed,
      ``Perennial.wp_combineSig,
      ``Perennial.wp_append32,
      ``Perennial.wp_global_append32,
      ``Perennial.child_index_bytes,
      ``Perennial.wp_derive_nil,
      ``Perennial.wp_derive_zero,
      ``Perennial.wp_derive_hardened_public,
      ``Perennial.wp_derive_normal,
      ``Perennial.wp_derive_hardened,
      ``Perennial.wp_prepareEquation,
      ``Perennial.wp_partial_encode, ``Perennial.wp_partial_decode,
      ``Perennial.wp_combined_nil, ``Perennial.wp_combined_key,
      ``Perennial.wp_context_key, ``Perennial.wp_signing_keys,
      ``Perennial.wp_customNonce, ``Perennial.wp_known_signers,
      ``Perennial.wp_nonce_reader, ``Perennial.wp_with_message,
      ``Perennial.wp_num_signers, ``Perennial.wp_final_sig, ``Perennial.wp_num_nonces,
      ``Perennial.peer_bounds, ``Perennial.peer_distinct, ``Perennial.wp_peer,
      ``Perennial.wp_public_nonce,
      ``Perennial.wp_field_mulLeft, ``Perennial.wp_point_fourDoubles,
      ``Perennial.wp_point_mul, ``Perennial.wp_point_mulChallenge, ``Perennial.wp_point_add, ``Perennial.wp_point_double,
      ``Perennial.wp_finish, ``Perennial.wp_field_addTo, ``Perennial.wp_field_subTo,
      ``Perennial.wp_field_mulTo, ``Perennial.wp_field_squareTo,
      ``Perennial.wp_field_mul, ``Perennial.wp_field_square,
      ``Perennial.wp_field_squares, ``Perennial.wp_field_inverse,
      ``Perennial.wp_point_affine, ``Perennial.rows_eq, ``Perennial.squareWords_eq,
      ``Perennial.wp_reduce, ``Perennial.wp_point_choose, ``Perennial.wp_lookup,
      ``Perennial.wp_lookupBase, ``Perennial.wp_signed_row, ``Perennial.wp_buildRows,
      ``Perennial.wp_mulBase, ``Perennial.wp_curve_init, ``Perennial.wp_mulBase_ready,
      ``Perennial.wp_compressed, ``Perennial.wp_PublicKey,
      ``Perennial.wp_point_equal, ``Perennial.wp_lift,
      ``Perennial.wp_decode, ``Perennial.wp_parseScalar, ``Perennial.wp_ValidScalar,
      ``Perennial.wp_AddScalars, ``Perennial.wp_global_read16, ``Perennial.read_value, ``Perennial.canonical_words,
      ``Perennial.wp_field_bytes, ``Perennial.wp_scalar_bytes, ``Perennial.bigBytes_eq,
      ``Perennial.wp_MaskedScalar, ``Perennial.wp_maskedScalar,
      ``Perennial.wp_ReduceWide, ``Perennial.wp_reduceWide, ``Perennial.wp_decodeChallenge, ``Perennial.wp_scalar_mul,
      ``Perennial.wp_mont, ``Perennial.wp_power521, ``Perennial.wp_power1152, ``Perennial.wp_scalar_neg,
      ``Perennial.wp_scalar_add, ``Perennial.wp_scalar_minus, ``Perennial.wp_scalar_choose,
      ``Perennial.wp_point_neg, ``Perennial.wp_field_triple,
      ``Perennial.wp_field_sub, ``Perennial.wp_field_add, ``Perennial.Limbs.field_add,
      ``Perennial.Limbs.scalar_add, ``Perennial.Limbs.scalar_neg,
      ``Perennial.wp_keys_init, ``Perennial.wp_bip32_init, ``Perennial.wp_schnorr_init,
      ``Perennial.wp_pubKey_nil, ``Perennial.wp_pubKey,
      ``Perennial.wp_public_equal_nil, ``Perennial.wp_public_equal_other_nil, ``Perennial.wp_public_equal,
      ``Perennial.wp_signature_equal_nil, ``Perennial.wp_signature_equal_other_nil,
      ``Perennial.wp_signature_equal, ``Perennial.wp_isPrivate_nil, ``Perennial.wp_isPrivate,
      ``Perennial.wp_newMaster_bad_length, ``Perennial.wp_privateKey_zero,
      ``Perennial.wp_privateKey, ``Perennial.wp_isPrivate_constructed,
      ``Perennial.be_word, ``Perennial.wp_append64, ``Perennial.wp_global_append64,
      ``Perennial.wp_serialize_x_nil, ``Perennial.wp_serialize_x,
      ``Perennial.wp_hashScalar, ``Perennial.wp_split, ``Perennial.wp_parsePoint,
      ``P521.Spec.packSEC_eq, ``P521.Spec.num_cons, ``P521.Spec.num_tail_bound,
      ``Perennial.packedSEC_bytes, ``Perennial.packedSEC_compressed, ``Perennial.unpacked_values,
      ``Perennial.wp_Pack, ``Perennial.wp_Unpack, ``Perennial.wp_packed,
      ``Perennial.wp_parsePacked, ``Perennial.wp_ValidPacked, ``Perennial.packedSEC_len,
      ``Perennial.wp_serialize_packed_nil, ``Perennial.wp_serialize_packed,
      ``Perennial.wp_parsePackedKey_length, ``Perennial.wp_parsePackedKey,
      ``Perennial.wp_ValidPoint, ``Perennial.wp_ValidSignature,
      ``Perennial.wp_challenge, ``Perennial.bytes_zero,
      ``Perennial.wp_parsePrivate_length, ``Perennial.wp_parsePrivate,
      ``Perennial.wp_parsePublic_length, ``Perennial.wp_parsePublic,
      ``Perennial.wp_parseX_length, ``Perennial.wp_parseX,
      ``Perennial.wp_parseSignature_length, ``Perennial.wp_parseSignature,
      ``Perennial.wp_shakeProfile, ``Perennial.wp_newMaster,
      ``Perennial.zero_wire, ``Perennial.wp_master_trace,
      ``Perennial.wp_private_step, ``Perennial.wp_public_step,
      ``Perennial.wp_node_public_nil, ``Perennial.wp_node_public,
      ``Perennial.wp_neuter_nil, ``Perennial.wp_neuter,
      ``Perennial.wp_ecPrivKey_nil, ``Perennial.wp_ecPrivKey,
      ``Perennial.wp_ecPubKey_nil, ``Perennial.wp_ecPubKey,
      ``Perennial.wp_verify_nil_key, ``Perennial.wp_verify_nil_signature,
      ``Perennial.wp_public_verify,
      ``Perennial.wp_addGenerator, ``Perennial.wp_negativeTriple, ``Perennial.wp_verify,
      ``Perennial.verifyTriple_iff, ``Perennial.public_verify_iff,
      ``Perennial.wp_key_pair_length, ``Perennial.wp_key_pair,
      ``Perennial.wp_partial, ``Perennial.wp_signingKey,
      ``Perennial.wp_parsePreSignature_length, ``Perennial.wp_parsePreSignature,
      ``Perennial.wp_preSignature_bytes, ``Perennial.wp_publicInput,
      ``Perennial.wp_publicInput_x, ``Perennial.wp_public_preSign,
      ``Perennial.wp_public_preVerify, ``Perennial.wp_adapt_missing,
      ``Perennial.wp_adapt_public, ``Perennial.wp_public_adaptVerified,
      ``Perennial.wp_extract_nil_adaptor, ``Perennial.wp_extract_missing,
      ``Perennial.wp_extract_public,
      ``Perennial.wp_adapt, ``Perennial.wp_adaptVerified, ``Perennial.wp_Extract,
      ``Perennial.wp_preVerify, ``Perennial.wp_preSign, ``Perennial.xor_wire, ``Perennial.wp_signature,
      ``Perennial.wp_expand, ``Perennial.wp_bind_message,
      ``Perennial.frame_bytes, ``Perennial.wp_frame,
      ``Perennial.wp_private_bytes, ``Perennial.wp_public_bytes,
      ``Perennial.wp_Compact, ``Perennial.wp_ExpandSignature,
      ``Perennial.compactBytes_spec, ``Perennial.expandBytes_spec, ``Perennial.compact_expand,
      ``Perennial.wp_signature_bytes, ``Perennial.wp_chainCode_nil, ``Perennial.wp_chainCode,
      ``Perennial.wp_signedDigit, ``Perennial.wp_scalar_bit,
      ``Perennial.parameter_values, ``Perennial.wp_group_key, ``Perennial.wp_isInfinity, ``Perennial.wp_prime, ``Perennial.wp_order,
      ``Perennial.wp_infinity, ``Perennial.wp_curveB, ``Perennial.wp_basePoint,
      ``Perennial.wp_add64, ``Perennial.carry64_nat, ``Perennial.wp_sub64,
      ``Perennial.borrow64_nat, ``Perennial.wp_mac, ``P521.add_eq, ``P521.sub_eq, ``P521.mac_bound,
      ``P521.high_word, ``P521.high_top, ``P521.correction_bound,
      ``P521.inverse_of_fermat, ``P521.field_product, ``P521.field_square, ``Perennial.wp_chooseWord, ``Perennial.wp_correction] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => ![``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms {extra}"
