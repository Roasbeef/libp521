(** The Rocq group stores arbitrary integer representatives. The
    imported formulas return a canonical pair after every operation.
    In particular, comparison of these pairs is ordinary equality. *)
From LeanImport Require Lean.
From Stdlib Require Import ZArith List Setoid Morphisms.
Require Import fv521.Fe fv521.fe_field fv521.curve fv521.cg_group fv521.Ecm.
Require Import Imported Encoding WireConstants.
Local Open Scope Z_scope.

Definition aff (x y : Z) := Aff (x mod p521) (y mod p521).
Definition view (zero : point) (f : Z -> Z -> point) (P : point) :=
  match P with Inf => zero | Aff x y => f x y end.
Definition branch (x y : Z) (yes no : point) :=
  if feqb x y then yes else no.
Definition raw := view Inf aff.

Lemma raw_eq : forall P Q, raw P = raw Q <-> pt_eq P Q.
Proof.
  intros [|x y] [|u v]; unfold raw, view, aff, pt_eq, feq.
  - tauto.
  - split; [discriminate | tauto].
  - split; [discriminate | tauto].
  - split; [intros E; inversion E; auto | intros [-> ->]; reflexivity].
Qed.

Lemma raw_self : forall P, pt_eq (raw P) P.
Proof. intros [|x y]; [reflexivity | split; apply feq_mod]. Qed.

Lemma raw_twice : forall P, raw (raw P) = raw P.
Proof. intros. apply raw_eq. apply raw_self. Qed.

Definition wire_add :=
  @WaystoneGroup_add Z point lit Z.sub Z.mul fdiv Inf aff view branch.

(** When both arguments are affine, the same chord or tangent is
    computed. Normalization happens after the branch on equal x. *)
Lemma affine_add : forall x y u v,
  wire_add (Aff x y) (Aff u v) = raw (pt_add (Aff x y) (Aff u v)).
Proof.
  intros. unfold wire_add, WaystoneGroup_add, WaystoneGroup_tangent,
    raw, view, branch, pt_add, pt_double.
  change (lit (Lean.Nat_of_nat 3)) with 3.
  change (lit (Lean.Nat_of_nat 2)) with 2.
  change (lit Lean.Nat_zero) with 0.
  destruct (feqb x u).
  - destruct (feqb y v); [destruct (feqb y 0)|]; rewrite ?Z.pow_2_r; reflexivity.
  - rewrite Z.pow_2_r. reflexivity.
Qed.

Theorem raw_add : forall P Q,
  raw (pt_add P Q) = wire_add (raw P) (raw Q).
Proof.
  intros P Q.
  transitivity (raw (pt_add (raw P) (raw Q))).
  - apply raw_eq. rewrite !raw_self. reflexivity.
  - destruct P, Q; try exact (raw_twice _); try reflexivity.
    symmetry. apply affine_add.
Qed.

Definition iterate (f : point -> point) (zero : point) (n : Z) :=
  Nat.iter (Z.to_nat n) f zero.

Definition wire_scale :=
  @WaystoneGroup_scale Z point lit Z.sub Z.mul fdiv Inf aff view branch Z iterate.

Theorem raw_scale : forall n P, 0 <= n ->
  raw (pt_mul n P) = wire_scale n (raw P).
Proof.
  intros n P H. rewrite pt_mul_eq, (proj2 (Z.ltb_ge n 0) H).
  unfold wire_scale, WaystoneGroup_scale, iterate.
  induction (Z.to_nat n) as [|i IH].
  - reflexivity.
  - cbn [pt_mul_nat Nat.iter nat_rect]. rewrite raw_add, IH. reflexivity.
Qed.

Definition wire_base := aff (@WaystoneWire_gx Z lit Z.add Z.mul)
                            (@WaystoneWire_gy Z lit Z.add Z.mul).

Lemma raw_generator : raw G521 = wire_base.
Proof. unfold wire_base. rewrite gx_eq, gy_eq. reflexivity. Qed.

Print Assumptions raw_eq.
Print Assumptions raw_add.
Print Assumptions raw_scale.
Print Assumptions raw_generator.
