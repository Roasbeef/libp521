(** A successful parse gives the caller the key object needed below.
    On failure the caller stops and the imported rule cannot hold. *)
Require Import fv521.base fv521.spec_fe fv521.spec_group fv521.spec_schnorr.
Require fv521.verif_ss_verify fv521.verif_sk_pubkey_parse.
Require Import Equivalence ConcreteBytes CVerifier.
Local Opaque Schnorr.decpoint Schnorr.Verify Schnorr.encpoint Sha256.sha256 concrete_bytes.

Corollary concrete_parse_failed : forall pk m sig,
  Zlength pk = 66 -> is_bytes pk -> Zlength sig = 131 -> is_bytes sig -> is_bytes m ->
  Schnorr.decpoint pk = None -> ~ concrete_bytes pk m sig.
Proof.
  intros pk m sig Lp Bp Ls Bs Bm D.
  rewrite <- (parsed_concrete_iff pk m sig Lp Bp Ls Bs Bm).
  unfold parsedVerify. rewrite D. discriminate.
Qed.

Definition concrete_verify_spec := verify_spec_for concrete_bytes.

Theorem body_concrete_verify :
  semax_body Vprog verif_ss_verify.Gprog f_secp521r1_schnorrsig_verify concrete_verify_spec.
Proof. exact (body_verify_for concrete_bytes parsed_concrete_iff). Qed.

Print Assumptions concrete_parse_failed.
Print Assumptions body_concrete_verify.
