import AdaptorPair
import ShortChallenge
import SchnorrEnd
import SchnorrMemoEager
import SchnorrMemoLog
import SchnorrTrial
import SchnorrMemoVerify
import HardenedMulti
import HardenedDLog
import MasterExposure
import SiblingWire
import MasterGuess
import MasterShared
import TreeExposure
import FreshDraw
import HardenedWide
import SchnorrPhysical
import SchnorrFrontendSplice
import SchnorrWireBudget
import SchnorrWireExperiment
import SchnorrSignatureMemo
import SchnorrLogCoverage
import SchnorrWireLog
import SchnorrLiftExact
import SchnorrAdapterBudget
import SchnorrChallengeCoupling
import SchnorrPrefixUniform
import SchnorrEager
import SchnorrDynamicLog
import SchnorrPrefixNonce
import SchnorrRoute
import SchnorrHidden
import HardenedAdaptiveSecurity
import MuSigAdaptiveBound
import MuSigShare
import MuSigTranscript
import MuSigSession
import MuSigReplayTrace
import MuSigReach
import MuSigHistory
import MuSigForgery
import MuSigScope
import MuSigFork
import MuSigLive
import MuSigProfile
import MuSigWide
import MuSigRawLive
import NormalizedSchnorr
import SchnorrOracle
import MuSigOracle
import MuSigPrior
import HDSecurity
import WideScalar
import P521Schnorr
import P521WideChallenge

/-! Reject unproved dependencies, including admissions in upstream
    security reductions. These are the ordinary Lean kernel axioms. -/

open Lean Elab Command in
run_cmd do
  for name in [
      ``P521.Spec.Security.AdaptorPair.pre_equation,
      ``P521.Spec.Security.AdaptorPair.extract_correct,
      ``P521.Spec.Security.AdaptorPair.extract_wire,
      ``P521.Spec.Security.AdaptorPair.success_le_dlog,
      ``P521.Spec.SchnorrAdapter.typed_average,
      ``P521.Spec.SchnorrAdapter.wire_to_typed,
      ``P521.Spec.SchnorrAdapter.wire_euf_cma,
      ``P521.Spec.SchnorrCurve.Short256.p521_short_cma,
      ``P521.Spec.SchnorrRoute.first32_prefix,
      ``P521.Spec.SchnorrRoute.uniform32_exact,
      ``P521.Spec.Security.MuSig.AggregateFork.weighted_hit,
      ``P521.Spec.SchnorrAdapter.restrictHash_run,
      ``P521.Spec.SchnorrAdapter.eager_coins,
      ``P521.Spec.SchnorrAdapter.eager_hash,
      ``P521.Spec.SchnorrAdapter.eager_sign,
      ``P521.Spec.SchnorrAdapter.target_preserves,
      ``P521.Spec.SchnorrAdapter.memo_eager_run,
      ``P521.Spec.SchnorrAdapter.logged_bind,
      ``P521.Spec.SchnorrAdapter.logged_pure,
      ``P521.Spec.SchnorrAdapter.logged_left,
      ``P521.Spec.SchnorrAdapter.logged_sign,
      ``P521.Spec.SchnorrAdapter.logged_erase,
      ``P521.Spec.SchnorrAdapter.memo_logged_run,
      ``P521.Spec.SchnorrAdapter.logged_mem_bind,
      ``P521.Spec.SchnorrAdapter.logged_coins,
      ``P521.Spec.SchnorrAdapter.logged_hash,
      ``P521.Spec.SchnorrAdapter.logged_covers,
      ``P521.Spec.SchnorrAdapter.memo_le_typed,
      ``P521.Spec.HDOracle.Multi.address_injective,
      ``P521.Spec.HDOracle.Multi.solve_sound,
      ``P521.Spec.HDOracle.Multi.extract,
      ``P521.Spec.HDOracle.Multi.tape_gap,
      ``P521.Spec.HDOracle.Multi.simulate_sound,
      ``P521.Spec.HDOracle.Multi.hardened_130,
      ``P521.Spec.HDOracle.prefix_gap,
      ``P521.Spec.HDOracle.wide_step,
      ``P521.Spec.HDOracle.adaptive_wide_advantage,
      ``P521.Spec.HDOracle.hardened_130,
      ``P521.Spec.HDOracle.prefixLoss_lt,
      ``P521.Spec.SchnorrAdapter.canonical_law,
      ``P521.Spec.SchnorrAdapter.canonical_of_law,
      ``P521.Spec.SchnorrAdapter.rolePrivate_view_nonce,
      ``P521.Spec.SchnorrAdapter.physical_canonical,
      ``P521.Spec.SchnorrAdapter.rolePublic_view,
      ``P521.Spec.SchnorrAdapter.physical_completed,
      ``P521.Spec.SchnorrAdapter.roleSign_view,
      ``P521.Spec.SchnorrAdapter.roleView_empty_law,
      ``P521.Spec.SchnorrAdapter.role_run_view,
      ``P521.Spec.SchnorrAdapter.role_run_memo,
      ``P521.Spec.SchnorrAdapter.splice_frontend,
      ``P521.Spec.SchnorrAdapter.restored_run_memo,
      ``P521.Spec.SchnorrAdapter.byteGame_reweighted_memo,
      ``P521.Spec.SchnorrAdapter.byteGame_lift_budget,
      ``P521.Spec.SchnorrAdapter.byteGame_lift_tv,
      ``P521.Spec.SchnorrAdapter.byteGame_le_memo,
      ``P521.Spec.SchnorrAdapter.privateAddr_actual,
      ``P521.Spec.SchnorrAdapter.relabel_roles_run,
      ``P521.Spec.SchnorrAdapter.memo_step_exact,
      ``P521.Spec.SchnorrAdapter.mixed_run_exact,
      ``P521.Spec.SchnorrAdapter.verifyBody_wire,
      ``P521.Spec.SchnorrAdapter.byteGame_raw,
      ``P521.Spec.SchnorrAdapter.witnessResponse_valid,
      ``P521.Spec.SchnorrAdapter.augmented_budget,
      ``P521.Spec.SchnorrAdapter.compiled_overlap_witness,
      ``P521.Spec.SchnorrAdapter.byte_overlap_witness,
      ``P521.Spec.SchnorrAdapter.byte_forgery_or_witness,
      ``P521.Spec.SchnorrAdapter.signBody_wire,
      ``P521.Spec.SchnorrAdapter.router_run,
      ``P521.Spec.SchnorrAdapter.eagerLookup_eq,
      ``P521.Spec.SchnorrRoute.reduce_liftRaw,
      ``P521.Spec.SchnorrAdapter.signLogged_erase,
      ``P521.Spec.SchnorrAdapter.signLogged_address,
      ``P521.Spec.SchnorrAdapter.adapter_budget,
      ``P521.Spec.Security.uniformLift_tv,
      ``P521.Spec.Security.reweighted_run,
      ``P521.Spec.SchnorrRoute.liftRaw_run,
      ``P521.Spec.SchnorrAdapter.runSign_hit,
      ``P521.Spec.SchnorrAdapter.runSign_miss,
      ``P521.Spec.SchnorrAdapter.round_sampled,
      ``P521.Spec.SchnorrAdapter.fs_sign_core,
      ``P521.Spec.SchnorrAdapter.eager_output_accepts,
      ``P521.Spec.SchnorrAdapter.dynamic_overlap_charge,
      ``P521.Spec.SchnorrRoute.route_rom,
      ``P521.Spec.SchnorrRoute.compile_shared,
      ``P521.Spec.SchnorrRoute.same_address_prefix,
      ``P521.Spec.SchnorrRoute.prefix_nonce_split,
      ``P521.Spec.SchnorrRoute.prefix_overlap_charge,
      ``P521.Spec.SchnorrRoute.prefix_consistent,
      ``P521.TwoRoleOracle.shared_run,
      ``P521.TwoRoleOracle.split_advantage,
      ``P521.Spec.Security.Nonce.Request.candidate_of_hit,
      ``P521.Spec.Security.Nonce.Request.address_eq_iff,
      ``P521.Spec.Security.Nonce.shared_run,
      ``P521.Spec.Security.Nonce.split_advantage,
      ``P521.Spec.SchnorrCurve.nonceWitness_sound,
      ``P521.Spec.SchnorrCurve.nonceWitness_complete,
      ``P521.Spec.SchnorrCurve.nonce_overlap_charge,
      ``P521.Spec.Security.MuSig.play_eq_replacement,
      ``P521.Spec.Security.MuSig.play_preserves_spent,
      ``P521.Spec.Security.MuSig.finish_rejected_message,
      ``P521.Spec.Security.MuSig.finish_rejected_pair,
      ``P521.Spec.Security.MuSig.cache_hit_bound,
      ``P521.Spec.Security.MuSig.adaptive_hit_bound,
      ``P521.Spec.Security.MuSig.adaptive_transcript,
      ``P521.Spec.Security.MuSig.clean_empty,
      ``P521.Spec.Security.MuSig.Clean.store_nonce,
      ``P521.Spec.Security.MuSig.prepare_cached,
      ``P521.Spec.Security.MuSig.attempt_cached,
      ``P521.Spec.Security.MuSig.play_replay,
      ``P521.Spec.Security.MuSig.transcript_replay,
      ``P521.Spec.Security.MuSig.fresh_replay_bound,
      ``P521.Spec.Security.MuSig.hitBudget_closed,
      ``P521.Spec.Security.MuSig.rejected_start,
      ``P521.Spec.Security.MuSig.rejected_finish_iff,
      ``P521.Spec.Security.MuSig.session_replay,
      ``P521.Spec.Security.MuSig.invalid_start,
      ``P521.Spec.Security.MuSig.agrees_empty,
      ``P521.Spec.Security.MuSig.step_support,
      ``P521.Spec.Security.MuSig.play_support,
      ``P521.Spec.Security.MuSig.replay_support,
      ``P521.Spec.Security.MuSig.support_iff_replays,
      ``P521.Spec.Security.MuSig.fresh_outside,
      ``P521.Spec.Security.MuSig.cached_empty,
      ``P521.Spec.Security.MuSig.shake_full,
      ``P521.Spec.Security.MuSig.shake_replay,
      ``P521.Spec.Security.MuSig.pair_support,
      ``P521.Spec.Security.MuSig.session_support,
      ``P521.Spec.Security.MuSig.start_rejection_support,
      ``P521.Spec.Security.MuSig.finish_rejection_support,
      ``P521.Spec.Security.MuSig.Issued.accepts,
      ``P521.Spec.Security.MuSig.play_handles,
      ``P521.Spec.Security.MuSig.transcript_authorized,
      ``P521.Spec.Security.MuSig.Authorized.share,
      ``P521.Spec.Security.MuSig.Authorized.retry,
      ``P521.Spec.Security.MuSig.Authorized.equation,
      ``P521.Spec.Security.MuSig.session_checked,
      ``P521.Spec.Security.MuSig.Pending.roster,
      ``P521.Spec.Security.MuSig.session_authorized,
      ``P521.Spec.Security.MuSig.Released.checked,
      ``P521.Spec.Security.MuSig.Target.Wins.ordered,
      ``P521.Spec.Security.MuSig.released_not_win,
      ``P521.Spec.Security.MuSig.session_not_win,
      ``P521.Spec.Security.MuSig.Target.Wins.equation,
      ``P521.Spec.Security.MuSig.Forgery.aggregate_le_ordered,
      ``P521.Spec.Security.MuSig.Forgery.nonce_gap,
      ``P521.Spec.Security.MuSig.Target.CrossRelease.checked,
      ``P521.Spec.Security.MuSig.Target.Wins.cross_iff,
      ``P521.Spec.Security.MuSig.Forgery.observe_authorized,
      ``P521.Spec.Security.MuSig.Forgery.advantage_eq_observe,
      ``P521.Spec.Security.MuSig.Forgery.ordered_split,
      ``P521.Spec.Security.MuSig.Forgery.cached_ordered_le,
      ``P521.Spec.Security.MuSig.AggregateFork.candidate_of_win,
      ``P521.Spec.Security.MuSig.AggregateFork.Candidate.wins_iff,
      ``P521.Spec.Security.MuSig.AggregateFork.selected_iff,
      ``P521.Spec.Security.MuSig.AggregateFork.replay_bound,
      ``P521.Spec.Security.MuSig.AggregateFork.candidate_bound,
      ``P521.Spec.Security.MuSig.Live.execute_cost,
      ``P521.Spec.Security.MuSig.Live.interact_cost,
      ``P521.Spec.Security.MuSig.Live.program_cost,
      ``P521.Spec.Security.MuSig.Live.parse_exact,
      ``P521.Spec.Security.MuSig.Live.parse_candidate,
      ``P521.Spec.Security.MuSig.Live.live_bound,
      ``P521.Spec.Security.MuSig.Live.finish_fixed,
      ``P521.Spec.Security.MuSig.Live.execute_fixed,
      ``P521.Spec.Security.MuSig.Live.released_iff,
      ``P521.Spec.Security.MuSig.Live.interact_fixed,
      ``P521.Spec.Security.MuSig.Live.check_fixed,
      ``P521.Spec.Security.MuSig.Live.trial_fixed,
      ``P521.Spec.Security.MuSig.Live.check_managed,
      ``P521.Spec.Security.MuSig.Live.wide_distance,
      ``P521.Spec.Security.MuSig.Live.wide_gap,
      ``P521.Spec.Security.MuSig.Live.wide_live_bound,
      ``P521.Spec.Security.MuSig.Live.averaged_bound,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.route_address,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.route_sound,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.address_injective,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.adapter_cost,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.Aligned.other,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.Aligned.put,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.compiled_check,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.byte_gap,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.byte_bound,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.ask_prefix,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.signing_read,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.verification_read,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.nonce_cost,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.begin_cost,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.respond_cost,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.shared_step_fixed,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.shared_sessions_fixed,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.shared_trial,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.submit_cost,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.raw_live_bound,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.submit_view,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.view_fixed,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.raw_trial,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.early_separate,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.early_route,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.other_domain,
      ``P521.Spec.Security.MuSig.Live.RawChallenge.raw_averaged_bound,
      ``P521.Spec.Security.MuSig.empty_transcript,
      ``P521.Spec.Security.MuSig.ShareRow.equation,
      ``P521.Spec.Security.MuSig.ShareRow.same_binding,
      ``P521.Spec.Security.MuSig.ShareFork.extract_correct,
      ``P521.Spec.Security.MuSig.ShareFork.success_le_dlog,
      ``P521.Spec.Security.MuSig.Transcript.read_iff,
      ``P521.Spec.Security.MuSig.Transcript.replay,
      ``P521.Spec.Security.MuSig.Transcript.accepts,
      ``P521.Spec.Security.MuSig.TranscriptFork.recorded_wins,
      ``P521.Spec.Security.MuSig.TranscriptFork.extract_correct,
      ``P521.Spec.Security.MuSig.TranscriptFork.success_le_dlog,
      ``P521.Spec.HDOracle.Multi.split_average,
      ``P521.Spec.HDOracle.Multi.master_wire,
      ``P521.Spec.HDOracle.Multi.master_gap,
      ``P521.Spec.HDOracle.wide_zero,
      ``P521.Spec.HDOracle.Multi.master_reject,
      ``P521.Spec.Security.schnorr_reject,
      ``P521.Spec.Security.MuSig.fresh_success,
      ``P521.Spec.HDOracle.Multi.master_wire_gap,
      ``P521.Spec.HDOracle.Multi.child_trace,
      ``P521.Spec.HDOracle.Multi.child_reply,
      ``P521.Spec.HDOracle.Multi.fresh_eq,
      ``P521.Spec.HDOracle.Multi.wire_eq,
      ``P521.Spec.HDOracle.Multi.programmed_master,
      ``P521.Spec.HDOracle.Multi.guess_bound,
      ``P521.Spec.HDOracle.Multi.until_probe,
      ``P521.Spec.HDOracle.Multi.opening_trace,
      ``P521.Spec.HDOracle.Multi.reference_eq,
      ``P521.Spec.HDOracle.Multi.master_change,
      ``P521.Spec.HDOracle.Multi.master_gap_shared,
      ``P521.Spec.HDOracle.Multi.shared_hardened,
      ``P521.Spec.HDOracle.Multi.other_label,
      ``P521.Spec.HDOracle.Multi.guesses_cons,
      ``P521.Spec.HDOracle.Multi.ProbeBudget.guesses_le,
      ``P521.Spec.HDOracle.Multi.shared_of_guesses,
      ``P521.Spec.HDOracle.Multi.walkLog_result,
      ``P521.Spec.HDOracle.Multi.walkLog_length,
      ``P521.Spec.HDOracle.Multi.play_descend,
      ``P521.Spec.HDOracle.Multi.walkLog_trace,
      ``P521.Spec.HDOracle.Multi.walkLog_guesses,
      ``P521.Spec.HDOracle.Multi.Tree.guess_bound,
      ``P521.Spec.HDOracle.Multi.tree_budget,
      ``P521.Spec.HDOracle.Multi.shared_tree,
      ``P521.Spec.HDOracle.Multi.master_runs,
      ``P521.Spec.HDOracle.Multi.wire_hardened,
      ``P521.Spec.HDOracle.Multi.master_hardened,
      ``P521.Spec.HDOracle.Multi.exact_log,
      ``P521.Spec.HDOracle.Multi.hardened_dlog,
      ``P521.Spec.HDOracle.adaptive_advantage,
      ``P521.Spec.Security.MuSig.sampled_success,
      ``P521.PackedSchnorr.complete,
      ``P521.PackedSchnorr.sound,
      ``P521.PackedSchnorr.hvzk,
      ``P521.PackedSchnorr.predictability,
      ``P521.PackedSchnorr.euf_cma,
      ``P521.Spec.Security.query_inj,
      ``P521.Spec.Security.wideIndex_bytes,
      ``P521.Spec.Security.wideBytes_index,
      ``P521.Spec.Security.wide_bias,
      ``P521.Spec.Security.Nonce.run_fresh,
      ``P521.Spec.Security.Nonce.run_hit,
      ``P521.Spec.Security.Nonce.run_replay,
      ``P521.Spec.Security.MuSig.run_fresh,
      ``P521.Spec.Security.MuSig.run_replay,
      ``P521.Spec.Security.MuSig.store_other,
      ``P521.Spec.Security.MuSig.prior_hits,
      ``P521.Spec.SchnorrCurve.packed_dlog,
      ``P521.Spec.SchnorrCurve.wire_valid,
      ``P521.Spec.SchnorrCurve.p521_euf_cma,
      ``P521.Spec.Security.reduction_tv,
      ``P521.Spec.Security.draw_comparison,
      ``P521.Spec.Security.challenge_tv,
      ``P521.Spec.HDOracle.master_advantage] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms: {extra}"
