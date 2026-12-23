(** This corollary expresses the verifier in terms of the exact encoding
    of each input. Point equality is congruence modulo the field prime. *)
From Stdlib Require Import ZArith List Bool Setoid Morphisms.
Require Import VST.zlist.sublist.
Require Import fv521.Fe fv521.fe_field fv521.Sc fv521.curve fv521.cg_group fv521.Ecm.
Require Import fv521.Sha256 fv521.Schnorr fv521.Schnorr_props.
Local Open Scope Z_scope.

Theorem Verify_canonical_iff : forall digest pk m sig,
  Zlength pk = 66 -> bytes_ok pk -> Zlength sig = 131 -> bytes_ok sig ->
  (Verify digest pk m sig = true <->
   exists P R s,
     on_curve P /\ is_infinite P = false /\ encpoint P = pk /\
     on_curve R /\ is_infinite R = false /\ 0 <= s < n521 /\ encsig R s = sig /\
     pt_eq (pt_mul s G521)
       (pt_add R (pt_mul (challenge digest (encpoint R) (encpoint P) m) P))).
Proof.
  intros digest pk m sig Lp Bp Ls Bs. split.
  - intro H. apply Verify_true_iff in H.
    destruct H as (P & R & s & Dp & Ds & E).
    destruct (decpoint_some pk P Lp Bp Dp) as (HP & IP & Ep).
    destruct (decsig_some sig R s Ls Bs Ds) as (HR & IR & Hs & Es).
    exists P, R, s.
    exact (conj HP (conj IP (conj Ep (conj HR (conj IR (conj Hs (conj Es E))))))).
  - intros (P & R & s & HP & IP & Ep & HR & IR & Hs & Es & E).
    subst pk sig.
    destruct (decpoint_encpoint P HP IP) as (P' & Dp & EqP).
    apply (proj2 (Verify_encsig_iff digest (encpoint P) m P' R s Dp HR IR Hs)).
    rewrite (encpoint_proper _ _ EqP). rewrite EqP. exact E.
Qed.

Print Assumptions Verify_canonical_iff.
