(** Interpret the same byte recurrence as the Lean verifier. All
    machine-independent arithmetic here is on mathematical integers. *)
From Stdlib Require Import ZArith List.
From LeanImport Require Lean.
Require Import fv521.conv_b66_lemmas.
Require Import Imported.
Import ListNotations.
Local Open Scope Z_scope.

Definition lit (n : Lean.Nat) := Z.of_nat (Lean.nat_of_Nat n).
Definition octet (x : Z) := [x].

Definition wide := @WaystoneWire_bigEndian Z (list Z)
  lit Z.div Z.modulo [] octet (@app Z).

Lemma wide_bytes : forall w x,
  wide w x = be_bytes (Lean.nat_of_Nat w) x.
Proof.
  induction w as [| w IH]; intros x.
  - reflexivity.
  - change (wide w (x / 256) ++ [x mod 256] =
      be_bytes (Lean.nat_of_Nat w) (x / 256) ++ [x mod 256]).
    rewrite IH. reflexivity.
Qed.

Definition wire_point := @WaystoneWire_point Z (list Z)
  lit Z.add Z.mul Z.div Z.modulo Z.pow [] octet (@app Z).

Definition wire_scalar := @WaystoneWire_scalar Z (list Z)
  lit Z.add Z.mul Z.div Z.modulo Z.pow [] octet (@app Z).

Definition wire_sig := @WaystoneWire_signature Z (list Z)
  lit Z.add Z.mul Z.div Z.modulo Z.pow [] octet (@app Z).

Lemma low_bytes : forall x,
  wide (Lean.Nat_of_nat 65) x = be_bytes 65 x.
Proof. intro x. rewrite wide_bytes. reflexivity. Qed.

Theorem wire_point_parts : forall x y,
  wire_point x y =
    (8 + 2 * (y mod 2) + x / 2^520) :: be_bytes 65 (x mod 2^520).
Proof. intros. rewrite <- low_bytes. reflexivity. Qed.

Theorem wire_scalar_parts : forall s,
  wire_scalar s =
    (16 + 4 * (s / 2^520)) :: be_bytes 65 (s mod 2^520).
Proof. intros. rewrite <- low_bytes. reflexivity. Qed.

Theorem wire_sig_parts : forall x y s,
  wire_sig x y s =
    (8 + 2 * (y mod 2) + x / 2^520 + (16 + 4 * (s / 2^520))) ::
    be_bytes 65 (x mod 2^520) ++ be_bytes 65 (s mod 2^520).
Proof. intros. rewrite <- !low_bytes. reflexivity. Qed.

Print Assumptions wide_bytes.
Print Assumptions wire_sig_parts.
