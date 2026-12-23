(** Join the imported acceptance relation to the functional verifier
    named in the C postcondition, including the public-key parser. *)
From Stdlib Require Import ZArith List Bool.
Require Import VST.zlist.sublist.
Require Import fv521.Sha256 fv521.Schnorr fv521.Schnorr_props.
Require Import VerifyCanonical Codec.
Local Open Scope Z_scope.

Theorem verify_iff_imported : forall digest pk m sig,
  Zlength pk = 66 -> bytes_ok pk -> Zlength sig = 131 -> bytes_ok sig ->
  (Verify digest pk m sig = true <-> accepts digest pk m sig).
Proof.
  intros digest pk m sig Lp Bp Ls Bs.
  rewrite (Verify_canonical_iff digest pk m sig Lp Bp Ls Bs).
  symmetry. apply accepts_iff.
Qed.

Corollary verify_sha256_iff : forall pk m sig,
  Zlength pk = 66 -> bytes_ok pk -> Zlength sig = 131 -> bytes_ok sig ->
  (Verify Sha256.sha256 pk m sig = true <-> accepts Sha256.sha256 pk m sig).
Proof. exact (verify_iff_imported Sha256.sha256). Qed.


Definition parsedVerify (pk m sig : list Z) :=
  match decpoint pk with
  | Some Q => Verify Sha256.sha256 (encpoint Q) m sig
  | None => false
  end.

Theorem parsed_iff_imported : forall pk m sig,
  Zlength pk = 66 -> bytes_ok pk -> Zlength sig = 131 -> bytes_ok sig ->
  (parsedVerify pk m sig = true <-> accepts Sha256.sha256 pk m sig).
Proof.
  intros pk m sig Lp Bp Ls Bs.
  unfold parsedVerify. rewrite <- (Verify_decpoint Sha256.sha256 pk m sig Lp Bp).
  exact (verify_sha256_iff pk m sig Lp Bp Ls Bs).
Qed.

Print Assumptions verify_iff_imported.
Print Assumptions verify_sha256_iff.
Print Assumptions parsed_iff_imported.
