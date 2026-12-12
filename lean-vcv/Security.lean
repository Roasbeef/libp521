import NormalizedSchnorr
import SchnorrOracle
import MuSigOracle
import MuSigPrior
import HDSecurity
import WideScalar

/-! Reject unproved dependencies, including admissions in upstream
    security reductions. These are the ordinary Lean kernel axioms. -/

open Lean Elab Command in
run_cmd do
  for name in [
      ``P521.NormalizedSchnorr.complete,
      ``P521.NormalizedSchnorr.sound,
      ``P521.NormalizedSchnorr.hvzk,
      ``P521.NormalizedSchnorr.predictability,
      ``P521.NormalizedSchnorr.euf_cma,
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
      ``P521.Spec.HDOracle.master_advantage] do
    let deps ← liftCoreM (collectAxioms name)
    let extra := deps.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{name} uses unexpected axioms: {extra}"
