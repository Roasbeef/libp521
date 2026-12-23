(** Connect the definitions from Lean to the byte-level specification
    in the Rocq development. Point equality here is field congruence. *)
From Stdlib Require Import ZArith List Lia Bool Setoid Morphisms String.
From LeanImport Require Lean.
Require Import VST.zlist.sublist.
Require Import fv521.Fe fv521.fe_field fv521.Sc fv521.curve fv521.cg_group fv521.Ecm.
Require Import fv521.Sha256 fv521.Schnorr fv521.sp_bytes fv521.sp_point fv521.sp_enc.
Require Import Imported Encoding WireConstants.
Import ListNotations.
Local Open Scope Z_scope.

Theorem point_eq : forall P,
  wire_point (x_of P) (y_of P) = encpoint P.
Proof. intro P. rewrite encpoint_cons, wire_point_parts. reflexivity. Qed.

Theorem scalar_eq : forall s, 0 <= s < n521 ->
  wire_scalar s = encscalar s.
Proof.
  intros s Hs. pose proof n521_range.
  rewrite wire_scalar_parts, encscalar_cons by lia. reflexivity.
Qed.

Theorem signature_eq : forall R s, 0 <= s < n521 ->
  wire_sig (x_of R) (y_of R) s = encsig R s.
Proof.
  intros R s Hs. pose proof n521_range.
  rewrite wire_sig_parts, encsig_cons by lia. f_equal. lia.
Qed.

Definition fold_bytes (f : Z -> Z -> Z) (z : Z) (bs : list Z) := fold_left f bs z.

Lemma read_eq : forall bs, @WaystoneWire_readInt Z (list Z) lit Z.add Z.mul fold_bytes bs = int bs.
Proof. reflexivity. Qed.

Definition wire_challenge (digest : list Z -> list Z) :=
  @WaystoneWire_challenge Z (list Z) lit Z.add Z.mul (@app Z) fold_bytes digest
    wire_tag.

Theorem challenge_eq : forall digest r q m,
  wire_challenge digest r q m = challenge digest r q m.
Proof.
  intros. unfold wire_challenge, WaystoneWire_challenge, challenge, hash.
  rewrite tag_eq, !app_assoc. reflexivity.
Qed.

Definition finite (P : point) := on_curve P /\ is_infinite P = false.

Definition accepts (digest : list Z -> list Z) :=
  @WaystoneWire_accepts Z (list Z) lit Z.add Z.mul Z.div Z.modulo Z.pow
    [] octet (@app Z) fold_bytes point Prop and (@ex point) (@ex Z)
    (@eq (list Z)) Z.le Z.lt finite x_of y_of G521 pt_add pt_mul pt_eq
    digest.

Theorem accepts_iff : forall digest pk m sig,
  accepts digest pk m sig <->
  exists Q R s,
    on_curve Q /\ is_infinite Q = false /\ encpoint Q = pk /\
    on_curve R /\ is_infinite R = false /\ 0 <= s < n521 /\ encsig R s = sig /\
    pt_eq (pt_mul s G521)
      (pt_add R (pt_mul (challenge digest (encpoint R) (encpoint Q) m) Q)).
Proof.
  intros digest pk m sig. symmetry.
  unfold accepts, WaystoneWire_accepts. rewrite order_eq.
  match goal with |- ?lhs <-> _ =>
  change (lhs <-> exists Q R s, finite Q /\ finite R /\ 0 <= s /\ s < n521 /\
    wire_point (x_of Q) (y_of Q) = pk /\ wire_sig (x_of R) (y_of R) s = sig /\
    pt_eq (pt_mul s G521) (pt_add R (pt_mul
      (wire_challenge digest (wire_point (x_of R) (y_of R))
        (wire_point (x_of Q) (y_of Q)) m) Q))) end.
  split.
  - intros (Q & R & s & HQ & IQ & Eq & HR & IR & Hs & Es & E).
    exists Q, R, s.
    rewrite !point_eq, signature_eq by exact Hs. rewrite challenge_eq.
    unfold finite. tauto.
  - intros (Q & R & s & [HQ IQ] & [HR IR] & H0 & Hs & Eq & Es & E).
    rewrite point_eq in Eq. rewrite signature_eq in Es by lia.
    rewrite !point_eq, challenge_eq in E.
    exists Q, R, s. tauto.
Qed.

Print Assumptions point_eq.
Print Assumptions scalar_eq.
Print Assumptions signature_eq.
Print Assumptions read_eq.
Print Assumptions challenge_eq.
Print Assumptions accepts_iff.
