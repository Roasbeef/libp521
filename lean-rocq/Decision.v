(** Both verifiers use the same exported rule, including the hash
    rounds and the affine formulas. Expose only the primitive operations
    used to interpret its integers, lists, field elements and words. *)
From Stdlib Require Import List Bool ZArith Lia Setoid Morphisms String.
Require Import VST.zlist.sublist.
Require Import fv521.Fe fv521.fe_field fv521.curve fv521.cg_group fv521.Ecm fv521.Sc.
Require Import fv521.Schnorr fv521.Schnorr_props fv521.Sha256.
Require Import Imported Encoding WireConstants Codec Parse Equivalence AffineGroup
  HashOps HashBridge ByteLists.
Import ListNotations.
Local Open Scope Z_scope.

Definition decision :=
  @WaystoneDecision_accepts Z (list Z) Z point Prop
    lit Z.add Z.sub Z.mul Z.div Z.modulo Z.pow [] octet (@app Z) fold_bytes
    and (@ex Z) Z.le Z.lt (@eq Z) (@eq (list Z))
    (@id Z) Z.sub Z.mul fdiv Inf aff view branch iterate (@eq point)
    Z (list Z) word32 (@id Z) sha256_add Z.lxor Z.land Z.lor inv32 Z.shiftr shl32
    (@Zlength Z) hash_repeat slice [] push32 get32 tabulate32 zip32 fold32 loop32.

(** First hash the literal tag. The outer digest covers both copies
    of this digest, the two encoded points and the message. *)
Lemma challenge_sha256 : forall R pk m, bytes_ok pk -> bytes_ok m ->
  wire_challenge hash_wire (encpoint R) pk m =
  challenge Sha256.sha256 (encpoint R) pk m.
Proof.
  intros R pk m Bp Bm. rewrite challenge_eq. unfold challenge, hash.
  assert (Bt : bytes_ok (utf8 "secp521r1-schnorr/challenge")).
  { vm_compute. repeat constructor; discriminate. }
  rewrite (hash_wire_sha256 _ Bt), hash_wire_sha256; [reflexivity|].
  rewrite !Forall_app. repeat split; auto using sha256_bytes, encpoint_range.
Qed.

Lemma equation_iff : forall Q R s pk m, 0 <= s -> bytes_ok pk -> bytes_ok m ->
  (wire_scale s wire_base =
    wire_add (raw R) (wire_scale (wire_challenge hash_wire (encpoint R) pk m) (raw Q)) <->
   pt_eq (pt_mul s G521)
    (pt_add R (pt_mul (challenge Sha256.sha256 (encpoint R) pk m) Q))).
Proof.
  intros Q R s pk m Hs Bp Bm.
  rewrite challenge_sha256 by assumption.
  rewrite <- raw_eq, raw_scale by exact Hs.
  rewrite raw_generator, raw_add, raw_scale; [reflexivity|].
  apply int_nonneg, sha256_bytes.
Qed.

Definition coords (x y : Z) :=
  (0 <= x < p521) /\ (0 <= y < p521) /\ feq (y*y + 3*x) (x*x*x + b521).

Lemma coords_of : forall P, on_curve P -> is_infinite P = false ->
    coords (x_of P) (y_of P) /\ aff (x_of P) (y_of P) = raw P.
Proof.
  intros [|x y] H I; [discriminate|]. split.
  - unfold coords. cbn [x_of y_of].
    do 2 (split; [apply Z.mod_pos_bound, p521_pos|]).
    rewrite !feq_mod. apply cubic. exact H.
  - exact (raw_twice (Aff x y)).
Qed.

Lemma coords_to : forall x y, coords x y ->
    on_curve (Aff x y) /\ x_of (Aff x y) = x /\ y_of (Aff x y) = y.
Proof.
  intros x y (Hx & Hy & H). split; [apply cubic; exact H |].
  cbn [x_of y_of]. split; apply Z.mod_small; assumption.
Qed.

Local Opaque WaystoneGroup_scale WaystoneGroup_add WaystoneWire_challenge
  WaystoneHash_digest WaystoneWire_gx WaystoneWire_gy WaystoneWire_point
  WaystoneWire_signature WaystoneWire_tag WaystoneWire_bigEndian.

Lemma decision_coords : forall pk m sig,
  decision pk m sig <-> exists qx qy rx ry s,
    coords qx qy /\ coords rx ry /\ 0 <= s /\ s < n521 /\
    wire_point qx qy = pk /\ wire_sig rx ry s = sig /\
    wire_scale s wire_base = wire_add (aff rx ry)
      (wire_scale (wire_challenge hash_wire (wire_point rx ry) pk m) (aff qx qy)).
Proof.
  intros pk m sig.
  unfold decision, WaystoneDecision_accepts, WaystoneDecision_rule, WaystoneWire_affine.
  rewrite prime_eq, coefficient_eq, order_eq.
  reflexivity.
Qed.

Theorem decision_iff : forall pk m sig, bytes_ok pk -> bytes_ok m ->
    (decision pk m sig <-> accepts Sha256.sha256 pk m sig).
Proof.
  intros pk m sig Bp Bm.
  rewrite decision_coords, accepts_iff. split.
  - intros (qx & qy & rx & ry & s & Q & R & H0 & Hs & Ek & Es & E).
    destruct (coords_to _ _ Q) as (HQ & XQ & YQ).
    destruct (coords_to _ _ R) as (HR & XR & YR).
    exists (Aff qx qy), (Aff rx ry), s.
    assert (K : encpoint (Aff qx qy) = pk) by (rewrite <- point_eq, XQ, YQ; exact Ek).
    refine (conj HQ (conj eq_refl (conj K (conj HR (conj eq_refl
      (conj (conj H0 Hs) (conj _ _))))))).
    + rewrite <- signature_eq, XR, YR by lia. exact Es.
    + rewrite K, <- equation_iff by assumption.
      rewrite <- point_eq, XR, YR. exact E.
  - intros (Q & R & s & HQ & IQ & Ek & HR & IR & Hs & Es & E).
    destruct (coords_of Q HQ IQ) as [Cq Eq].
    destruct (coords_of R HR IR) as [Cr Er].
    exists (x_of Q), (y_of Q), (x_of R), (y_of R), s.
    rewrite !point_eq, signature_eq by exact Hs.
    rewrite Eq, Er, equation_iff by (try assumption; lia).
    rewrite Ek in E. tauto.
Qed.

Corollary parsed_decision_iff : forall pk m sig,
    Zlength pk = 66 -> bytes_ok pk -> Zlength sig = 131 -> bytes_ok sig -> bytes_ok m ->
    (parsedVerify pk m sig = true <-> decision pk m sig).
Proof.
  intros pk m sig Lp Bp Ls Bs Bm. rewrite decision_iff by assumption.
  exact (parsed_iff_imported pk m sig Lp Bp Ls Bs).
Qed.

(** Use lists of unsigned byte values at the boundary with Lean. *)
Corollary parsed_lists : forall pk m sig : list nat,
    List.length pk = 66%nat -> List.length sig = 131%nat ->
    Forall (fun b => (b < 256)%nat) pk -> Forall (fun b => (b < 256)%nat) m ->
    Forall (fun b => (b < 256)%nat) sig ->
    (parsedVerify (map Z.of_nat pk) (map Z.of_nat m) (map Z.of_nat sig) = true <->
     decision (map Z.of_nat pk) (map Z.of_nat m) (map Z.of_nat sig)).
Proof.
  intros pk m sig Lp Ls Bp Bm Bs.
  apply parsed_decision_iff; try (apply nat_bytes_range; assumption).
  - rewrite nat_bytes_length, Lp. reflexivity.
  - rewrite nat_bytes_length, Ls. reflexivity.
Qed.

Print Assumptions challenge_sha256.
Print Assumptions equation_iff.
Print Assumptions decision_iff.
Print Assumptions parsed_decision_iff.
Print Assumptions parsed_lists.
