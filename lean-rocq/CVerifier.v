(** The parser transfers the key object to the caller on success.
    Retain the input bytes as a logical parameter of verification. *)
Require Import fv521.base fv521.spec_fe fv521.spec_group fv521.spec_schnorr.
Require fv521.verif_ss_verify fv521.verif_sk_pubkey_parse.
Require Import Equivalence Codec Parse Decision NatDecision.

Local Opaque Schnorr.decpoint Schnorr.Verify Schnorr.encpoint Sha256.sha256 accepts point_bytes decision accepted_bytes.

Lemma parse_failed : forall pk m sig,
  Zlength pk = 66 -> is_bytes pk -> Zlength sig = 131 -> is_bytes sig ->
  Schnorr.decpoint pk = None -> ~ accepts Sha256.sha256 pk m sig.
Proof.
  intros pk m sig Lp Bp Ls Bs D.
  rewrite <- (parsed_iff_imported pk m sig Lp Bp Ls Bs).
  unfold parsedVerify. rewrite D. discriminate.
Qed.

Corollary decision_parse_failed : forall pk m sig,
  Zlength pk = 66 -> is_bytes pk -> Zlength sig = 131 -> is_bytes sig -> is_bytes m ->
  Schnorr.decpoint pk = None -> ~ accepted_bytes pk m sig.
Proof.
  intros pk m sig Lp Bp Ls Bs Bm D.
  rewrite accepted_bytes_iff, decision_iff by assumption.
  exact (parse_failed pk m sig Lp Bp Ls Bs D).
Qed.

Local Lemma proj_sumbool (A B : Prop) (d : {A} + {B}) :
  (if d then true else false) = true -> A.
Proof. destruct d; [auto | discriminate]. Qed.

(** The parser's status bit is determined by the imported affine
    equation and encoding. Preserve the concrete key for verify. *)
Definition wire_parse_spec :=
 DECLARE _secp521r1_ec_pubkey_parse
 WITH ctx : val, out : val, input : val, c : share, k : share, i : share,
      pk : list Z, gv : globals
 PRE [ tptr t_ctx, tptr t_pubkey, tptr tuchar ]
   PROP (readable_share c; writable_share k; readable_share i;
         Zlength pk = 66; is_bytes pk)
   PARAMS (ctx; out; input) GLOBALS (gv)
   SEP (ctx_base_at c ctx; data_at_ k t_pubkey out; bytes_at i pk input; fe_const_b_rep gv)
 POST [ tint ]
   EX ok : bool,
   PROP (ok = true <-> point_bytes pk; ok = is_some (Schnorr.decpoint pk))
   RETURN (bool_int ok)
   SEP (ctx_base_at c ctx;
        match Schnorr.decpoint pk with
        | Some P => pubkey_at k P out
        | None => bytes_at k (Zrepeat 0 144) out
        end; bytes_at i pk input; fe_const_b_rep gv).

Lemma parse_sub : funspec_sub (snd ec_pubkey_parse_spec) (snd wire_parse_spec).
Proof.
  do_funspec_sub.
  destruct w as [[[[[[[ctx out] input] c] k] i] pk] gv].
  unfold convertPre. simpl. Intros.
  Exists (ctx, out, input, c, k, i, pk, gv) emp.
  simpl. entailer!!.
  intros. Exists (is_some (Schnorr.decpoint pk)). entailer!!.
  rewrite <- (parse_iff pk H3 H4).
  destruct (Schnorr.decpoint pk); simpl.
  - split; [intro; eauto | reflexivity].
  - split; [discriminate | intros [? E]; discriminate].
Qed.

Theorem body_wire_parse :
  semax_body Vprog verif_sk_pubkey_parse.Gprog f_secp521r1_ec_pubkey_parse wire_parse_spec.
Proof.
  eapply semax_body_funspec_sub.
  - exact verif_sk_pubkey_parse.body_ec_pubkey_parse.
  - exact parse_sub.
  - match goal with |- list_norepet ?xs =>
      exact (proj_sumbool _ _ (list_norepet_dec ident_eq xs) eq_refl)
    end.
Qed.

(** The two acceptance predicates have the same C preconditions,
    memory footprint and return convention. Only the proposition
    describing a successful return changes. *)
Section Verify.
Variable accept : list Z -> list Z -> list Z -> Prop.

Definition verify_spec_for :=
 DECLARE _secp521r1_schnorrsig_verify
 WITH ctx : val, sp : val, mp : val, key : val, c : share, s : share,
      h : share, k : share, sig : list Z, m : list Z, P : point, gv : globals, pk : list Z
 PRE [ tptr t_ctx, tptr tuchar, tptr tuchar, tulong, tptr t_pubkey ]
   PROP (readable_share c; readable_share s; readable_share h; readable_share k;
         Zlength sig = 131; is_bytes sig; is_bytes m; Zlength m < 2 ^ 60;
         Zlength pk = 66; is_bytes pk; Schnorr.decpoint pk = Some P)
   PARAMS (ctx; sp; mp; Vlong (Int64.repr (Zlength m)); key) GLOBALS (gv)
   SEP (ctx_base_at c ctx; bytes_at s sig sp; msg_at h m mp; pubkey_at k P key;
        schnorr_consts gv)
 POST [ tint ]
   EX ok : bool,
   PROP (ok = true <-> accept pk m sig)
   RETURN (bool_int ok)
   SEP (ctx_base_at c ctx; bytes_at s sig sp; msg_at h m mp; pubkey_at k P key;
        schnorr_consts gv).

Hypothesis agrees : forall pk m sig,
  Zlength pk = 66 -> is_bytes pk -> Zlength sig = 131 -> is_bytes sig -> is_bytes m ->
  (parsedVerify pk m sig = true <-> accept pk m sig).

Lemma verify_sub_for : funspec_sub (snd schnorrsig_verify_spec) (snd verify_spec_for).
Proof.
  do_funspec_sub.
  destruct w as [w pk]. destruct w as [[[[[[[[[[[ctx sp] mp] key] c] s] h] k] sig] m] P] gv].
  unfold convertPre. simpl. Intros.
  Exists (ctx, sp, mp, key, c, s, h, k, sig, m, P, gv) emp.
  simpl. entailer!!.
  intros. Exists (Schnorr.Verify Sha256.sha256 (Schnorr.encpoint P) m sig).
  entailer!!.
  pose proof (agrees pk m sig H8 H9 H4 H5 H6) as E.
  unfold parsedVerify in E. rewrite H10 in E. exact E.
Qed.

Theorem body_verify_for :
  semax_body Vprog verif_ss_verify.Gprog f_secp521r1_schnorrsig_verify verify_spec_for.
Proof.
  eapply semax_body_funspec_sub.
  - exact verif_ss_verify.body_schnorrsig_verify.
  - exact verify_sub_for.
  - match goal with |- list_norepet ?xs =>
      exact (proj_sumbool _ _ (list_norepet_dec ident_eq xs) eq_refl)
    end.
Qed.

End Verify.

Definition wire_verify_spec := verify_spec_for accepted_bytes.

Lemma parsed_accepted_iff : forall pk m sig,
  Zlength pk = 66 -> is_bytes pk -> Zlength sig = 131 -> is_bytes sig -> is_bytes m ->
  (parsedVerify pk m sig = true <-> accepted_bytes pk m sig).
Proof.
  intros pk m sig Lp Bp Ls Bs Bm. rewrite accepted_bytes_iff by assumption.
  exact (parsed_decision_iff pk m sig Lp Bp Ls Bs Bm).
Qed.

Lemma verify_sub : funspec_sub (snd schnorrsig_verify_spec) (snd wire_verify_spec).
Proof. exact (verify_sub_for accepted_bytes parsed_accepted_iff). Qed.

Theorem body_wire_verify :
  semax_body Vprog verif_ss_verify.Gprog f_secp521r1_schnorrsig_verify wire_verify_spec.
Proof. exact (body_verify_for accepted_bytes parsed_accepted_iff). Qed.

Print Assumptions parse_failed.
Print Assumptions decision_parse_failed.
Print Assumptions body_wire_parse.
Print Assumptions body_wire_verify.
