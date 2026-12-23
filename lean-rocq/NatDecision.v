(** Use the same carriers as Refinement.decision. Bytes, hashes, lengths
    and scalars use naturals. The affine formulas use signed integers,
    since the slope can involve the difference of two coordinates. *)
From Stdlib Require Import List ZArith Lia.
From LeanImport Require Lean.
Require Import fv521.Fe fv521.fe_field fv521.curve fv521.Sc.
Require Import Imported Encoding WireConstants Codec AffineGroup HashBridge
  ByteLists Decision NatHash NatDigest Equivalence.
Import ListNotations.
Local Open Scope Z_scope.

Local Opaque Lean.nat_of_Nat.
Ltac transport_limbs name :=
  unfold name, WaystoneWire_limb; cbv beta zeta;
  repeat first [rewrite Nat2Z.inj_add | rewrite Nat2Z.inj_mul]; unfold lit; reflexivity.

Lemma natural_gx :
    Z.of_nat (@WaystoneWire_gx nat Lean.nat_of_Nat Nat.add Nat.mul) =
    @WaystoneWire_gx Z lit Z.add Z.mul.
Proof. transport_limbs WaystoneWire_gx. Qed.

Lemma natural_gy :
    Z.of_nat (@WaystoneWire_gy nat Lean.nat_of_Nat Nat.add Nat.mul) =
    @WaystoneWire_gy Z lit Z.add Z.mul.
Proof. transport_limbs WaystoneWire_gy. Qed.

Lemma natural_prime :
    Z.of_nat (@WaystoneWire_prime nat Lean.nat_of_Nat Nat.add Nat.mul) = p521.
Proof. rewrite <- prime_eq. transport_limbs WaystoneWire_prime. Qed.

Lemma natural_b :
    Z.of_nat (@WaystoneWire_coefficient nat Lean.nat_of_Nat Nat.add Nat.mul) = b521.
Proof. rewrite <- coefficient_eq. transport_limbs WaystoneWire_coefficient. Qed.

Lemma natural_order :
    Z.of_nat (@WaystoneWire_order nat Lean.nat_of_Nat Nat.add Nat.mul) = n521.
Proof. rewrite <- order_eq. transport_limbs WaystoneWire_order. Qed.

Definition natural_tag :=
  @WaystoneWire_tag nat (list nat) Lean.nat_of_Nat Nat.add Nat.mul Nat.div Nat.modulo
    [] (fun x => [x]) (@app nat).

Lemma natural_tag_eq : map Z.of_nat natural_tag = wire_tag.
Proof.
  unfold natural_tag, wire_tag, WaystoneWire_tag.
  fold natural_encode wide. rewrite natural_encode_eq. apply f_equal.
  transport_limbs WaystoneWire_tagWord.
Qed.

Definition natural_point :=
  @WaystoneWire_point nat (list nat) Lean.nat_of_Nat Nat.add Nat.mul Nat.div Nat.modulo
    Nat.pow [] (fun x => [x]) (@app nat).

Definition natural_sig :=
  @WaystoneWire_signature nat (list nat) Lean.nat_of_Nat Nat.add Nat.mul Nat.div Nat.modulo
    Nat.pow [] (fun x => [x]) (@app nat).

Ltac transport_encoding :=
  unfold WaystoneWire_pointHeader, WaystoneWire_low, WaystoneWire_splitAt;
  fold natural_encode wide; rewrite !map_app, !natural_encode_eq; cbn [map];
  repeat first [rewrite Nat2Z.inj_add | rewrite Nat2Z.inj_mul | rewrite Nat2Z.inj_div |
                rewrite Nat2Z.inj_mod | rewrite Nat2Z.inj_pow];
  unfold lit; reflexivity.

Lemma natural_point_eq : forall x y,
    map Z.of_nat (natural_point x y) = wire_point (Z.of_nat x) (Z.of_nat y).
Proof.
  intros. unfold natural_point, wire_point, WaystoneWire_point. transport_encoding.
Qed.

Lemma natural_sig_eq : forall x y s,
    map Z.of_nat (natural_sig x y s) =
    wire_sig (Z.of_nat x) (Z.of_nat y) (Z.of_nat s).
Proof.
  intros. unfold natural_sig, wire_sig, WaystoneWire_signature, WaystoneWire_scalarHeader.
  transport_encoding.
Qed.

Definition natural_valid :=
  @WaystoneWire_affine nat Lean.nat_of_Nat Nat.add Nat.mul Nat.modulo
    Prop and Nat.le Nat.lt (@eq nat).

Lemma natural_valid_iff : forall x y,
    natural_valid x y <-> coords (Z.of_nat x) (Z.of_nat y).
Proof.
  intros x y. unfold natural_valid, WaystoneWire_affine, coords, feq. cbv beta zeta.
  rewrite <- (Nat2Z.inj_iff (_ mod _)%nat (_ mod _)%nat),
    !Nat2Z.inj_lt, !Nat2Z.inj_le, !Nat2Z.inj_mod, !Nat2Z.inj_add, !Nat2Z.inj_mul,
    natural_prime, natural_b.
  reflexivity.
Qed.

Lemma same_bytes : forall a b : list nat,
    a = b <-> map Z.of_nat a = map Z.of_nat b.
Proof.
  split; [intros ->; reflexivity|].
  intro H. apply (f_equal (map Z.to_nat)) in H.
  rewrite !nat_bytes_roundtrip in H. exact H.
Qed.

Definition natural_scale :=
  @WaystoneGroup_scale Z point lit Z.sub Z.mul fdiv Inf aff view branch nat
    (fun f z n => Nat.iter n f z).
Lemma natural_scale_eq : forall n P,
    natural_scale n P = wire_scale (Z.of_nat n) P.
Proof.
  intros. unfold natural_scale, wire_scale, WaystoneGroup_scale, iterate.
  rewrite Nat2Z.id. reflexivity.
Qed.

Definition natural_challenge :=
  @WaystoneWire_challenge nat (list nat) Lean.nat_of_Nat Nat.add Nat.mul (@app nat)
    (fun f z bs => fold_left f bs z) natural_digest natural_tag.

Local Opaque natural_tag wire_tag.

Lemma mapped_digest : forall xs, map Z.of_nat (natural_digest xs) = hash_wire (map Z.of_nat xs).
Proof. intros. rewrite natural_digest_eq. apply hash_nat_wire_eq. Qed.

Local Opaque natural_digest hash_wire.

Lemma natural_challenge_eq : forall r q m,
    Z.of_nat (natural_challenge r q m) =
    wire_challenge hash_wire (map Z.of_nat r) (map Z.of_nat q) (map Z.of_nat m).
Proof.
  intros. unfold natural_challenge, wire_challenge, WaystoneWire_challenge.
  cbv beta zeta. fold natural_read.
  rewrite natural_read_eq, mapped_digest, !map_app.
  rewrite (mapped_digest natural_tag). rewrite natural_tag_eq.
  reflexivity.
Qed.

Local Transparent natural_tag wire_tag natural_digest hash_wire.

Definition natural_decision :=
  @WaystoneDecision_accepts nat (list nat) Z point Prop
    Lean.nat_of_Nat Nat.add Nat.sub Nat.mul Nat.div Nat.modulo Nat.pow
    [] (fun x => [x]) (@app nat) (fun f z bs => fold_left f bs z)
    and (@ex nat) Nat.le Nat.lt (@eq nat) (@eq (list nat))
    Z.of_nat Z.sub Z.mul fdiv Inf aff view branch (fun f z n => Nat.iter n f z) (@eq point)
    nat (list nat) natural_word (@id nat) natural_add Nat.lxor Nat.land Nat.lor
    natural_inv Nat.shiftr natural_shl (@length nat) natural_repeat natural_slice
    [] natural_push natural_get natural_tabulate natural_zip natural_fold natural_loop.

Local Opaque WaystoneGroup_scale WaystoneGroup_add WaystoneWire_challenge
  WaystoneHash_digest WaystoneWire_gx WaystoneWire_gy WaystoneWire_point
  WaystoneWire_signature WaystoneWire_tag WaystoneWire_bigEndian WaystoneWire_affine
  WaystoneWire_order.

Definition witnessed (pk m sig : list nat) (qx qy rx ry s : nat) :=
  natural_valid qx qy /\ natural_valid rx ry /\ (0 <= s)%nat /\
  (s < @WaystoneWire_order nat Lean.nat_of_Nat Nat.add Nat.mul)%nat /\
  natural_point qx qy = pk /\ natural_sig rx ry s = sig /\
  natural_scale s wire_base =
    wire_add (aff (Z.of_nat rx) (Z.of_nat ry))
      (natural_scale (natural_challenge (natural_point rx ry) pk m)
        (aff (Z.of_nat qx) (Z.of_nat qy))).

Lemma natural_coords : forall pk m sig,
    natural_decision pk m sig <-> exists qx qy rx ry s, witnessed pk m sig qx qy rx ry s.
Proof.
  intros pk m sig.
  unfold natural_decision, WaystoneDecision_accepts, WaystoneDecision_rule.
  rewrite natural_gx, natural_gy. reflexivity.
Qed.

Lemma witnessed_iff : forall pk m sig qx qy rx ry s,
  witnessed pk m sig qx qy rx ry s <->
  let x := Z.of_nat qx in let y := Z.of_nat qy in
  let u := Z.of_nat rx in let v := Z.of_nat ry in let z := Z.of_nat s in
  coords x y /\ coords u v /\ 0 <= z /\ z < n521 /\
  wire_point x y = map Z.of_nat pk /\ wire_sig u v z = map Z.of_nat sig /\
  wire_scale z wire_base = wire_add (aff u v)
    (wire_scale (wire_challenge hash_wire (wire_point u v)
        (map Z.of_nat pk) (map Z.of_nat m)) (aff x y)).
Proof.
  intros. unfold witnessed.
  rewrite !natural_valid_iff, Nat2Z.inj_le, Nat2Z.inj_lt, natural_order.
  rewrite (same_bytes _ pk), (same_bytes _ sig), natural_sig_eq, !natural_scale_eq,
    natural_challenge_eq, !natural_point_eq. reflexivity.
Qed.

(** The reverse implication needs all five lower bounds. An arbitrary
    negative integer would lose information on conversion to nat. *)
Theorem natural_decision_iff : forall pk m sig,
    natural_decision pk m sig <->
    decision (map Z.of_nat pk) (map Z.of_nat m) (map Z.of_nat sig).
Proof.
  intros. rewrite natural_coords, decision_coords. split.
  - intros (x & y & u & v & z & H).
    exists (Z.of_nat x), (Z.of_nat y), (Z.of_nat u), (Z.of_nat v), (Z.of_nat z).
    exact (proj1 (witnessed_iff _ _ _ _ _ _ _ _) H).
  - intros (x & y & u & v & z & Q & R & Hz & H).
    exists (Z.to_nat x), (Z.to_nat y), (Z.to_nat u), (Z.to_nat v), (Z.to_nat z).
    apply witnessed_iff. cbv zeta. unfold coords in Q, R.
    rewrite !Z2Nat.id by lia. exact (conj Q (conj R (conj Hz H))).
Qed.

Theorem parsed_natural_iff : forall pk m sig : list nat,
    length pk = 66%nat -> length sig = 131%nat ->
    Forall (fun b => (b < 256)%nat) pk -> Forall (fun b => (b < 256)%nat) m ->
    Forall (fun b => (b < 256)%nat) sig ->
    (parsedVerify (map Z.of_nat pk) (map Z.of_nat m) (map Z.of_nat sig) = true <->
     natural_decision pk m sig).
Proof.
  intros. rewrite natural_decision_iff. apply parsed_lists; assumption.
Qed.

Print Assumptions natural_decision_iff.
Print Assumptions parsed_natural_iff.

(** The C contracts represent an unsigned byte by its integer value. *)
Definition accepted_bytes (pk m sig : list Z) :=
  natural_decision (map Z.to_nat pk) (map Z.to_nat m) (map Z.to_nat sig).

Lemma accepted_bytes_iff : forall pk m sig,
    Forall (fun b => 0 <= b < 256) pk -> Forall (fun b => 0 <= b < 256) m ->
    Forall (fun b => 0 <= b < 256) sig ->
    (accepted_bytes pk m sig <-> decision pk m sig).
Proof.
  intros. unfold accepted_bytes. rewrite natural_decision_iff.
  rewrite !int_bytes_roundtrip by assumption. reflexivity.
Qed.

Print Assumptions accepted_bytes_iff.
