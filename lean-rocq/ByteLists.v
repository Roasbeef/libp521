(** The wire represents each byte by its unsigned value. Conversion
    between natural and integer lists preserves every byte, including
    leading zeros. The inverse needs the lower bound on integer bytes. *)
From Stdlib Require Import List ZArith Lia.
Require Import VST.zlist.sublist.
Require Import fv521.Fe HashOps.
Import ListNotations.
Local Open Scope Z_scope.

Lemma nat_bytes_range : forall l,
  Forall (fun b : nat => (b < 256)%nat) l <->
  Forall (fun b => 0 <= b < 256) (map Z.of_nat l).
Proof.
  intro l. rewrite List.Forall_map. split; apply Forall_impl; intros; lia.
Qed.

Lemma nat_bytes_roundtrip : forall l, map Z.to_nat (map Z.of_nat l) = l.
Proof.
  intro l. rewrite map_map. induction l as [|x xs IH]; [reflexivity|].
  cbn [map]. rewrite Nat2Z.id, IH. reflexivity.
Qed.

Lemma int_bytes_roundtrip : forall bs,
  Forall (fun b => 0 <= b < 256) bs -> map Z.of_nat (map Z.to_nat bs) = bs.
Proof.
  intros bs H. rewrite map_map. induction H as [|b bs Hb Hbs IH]; [reflexivity|].
  cbn [map]. rewrite Z2Nat.id by lia. rewrite IH. reflexivity.
Qed.

Lemma int_bytes_range : forall bs, Forall (fun b => 0 <= b < 256) bs ->
    Forall (fun b : nat => (b < 256)%nat) (map Z.to_nat bs).
Proof.
  intros bs H. apply nat_bytes_range. rewrite int_bytes_roundtrip by assumption. assumption.
Qed.

Lemma nat_bytes_length : forall l, Zlength (map Z.of_nat l) = Z.of_nat (length l).
Proof. intros. rewrite Zlength_map, Zlength_correct. reflexivity. Qed.

Lemma int_bytes_length : forall bs, length (map Z.to_nat bs) = Z.to_nat (Zlength bs).
Proof. intros. rewrite length_map, Zlength_correct, Nat2Z.id. reflexivity. Qed.

Lemma nat_bytes_nth : forall l i,
  nth i (map Z.of_nat l) 0 = Z.of_nat (nth i l 0%nat).
Proof. intros. exact (map_nth Z.of_nat l 0%nat i). Qed.

Lemma nat_bytes_slice : forall l i j,
  slice (map Z.of_nat l) (Z.of_nat i) (Z.of_nat j) =
  map Z.of_nat (firstn (j - i) (skipn i l)).
Proof.
  intros. unfold slice. rewrite Z2Nat.inj_sub by lia.
  rewrite !Nat2Z.id, skipn_map, firstn_map. reflexivity.
Qed.

Lemma nat_bytes_be : forall l,
  be_val (map Z.of_nat l) =
  Z.of_nat (fold_left (fun a b => (a * 256 + b)%nat) l 0%nat).
Proof.
  intro l. unfold be_val.
  assert (H : forall acc,
    fold_left (fun a b => a * 256 + b) (map Z.of_nat l) (Z.of_nat acc) =
    Z.of_nat (fold_left (fun a b => (a * 256 + b)%nat) l acc)).
  { induction l as [|x xs IH]; intro a; [reflexivity|].
    cbn [map fold_left]. change 256 with (Z.of_nat 256).
    rewrite <- Nat2Z.inj_mul, <- Nat2Z.inj_add. apply IH. }
  exact (H 0%nat).
Qed.

Print Assumptions nat_bytes_range.
Print Assumptions nat_bytes_roundtrip.
Print Assumptions int_bytes_roundtrip.
Print Assumptions nat_bytes_be.
