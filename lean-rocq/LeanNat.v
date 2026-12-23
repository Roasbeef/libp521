(** Lean and Rocq both use zero and successor. Check that converting
    after the operation gives the same number as converting the inputs
    first. In particular, both subtractions stop at zero. *)
From LeanImport Require Lean.
From Stdlib Require Import Arith.
Require Import Concrete.

Local Abbreviation val := Lean.nat_of_Nat.

Lemma add_val (x y : Lean.Nat) : val (Nat_add x y) = val x + val y.
Proof.
  induction y as [|y IH].
  - rewrite Nat.add_0_r. reflexivity.
  - change (S (val (Nat_add x y)) = val x + S (val y)).
    now rewrite IH, Nat.add_succ_r.
Qed.

Lemma mul_val (x y : Lean.Nat) : val (Nat_mul x y) = val x * val y.
Proof.
  induction y as [|y IH].
  - rewrite Nat.mul_0_r. reflexivity.
  - change (val (Nat_add (Nat_mul x y) x) = val x * S (val y)).
    now rewrite add_val, IH, Nat.mul_succ_r.
Qed.

Lemma pow_val (x y : Lean.Nat) : val (Nat_pow x y) = val x ^ val y.
Proof.
  induction y as [|y IH].
  - reflexivity.
  - change (val (Nat_mul (Nat_pow x y) x) = val x ^ S (val y)).
    rewrite mul_val, IH. apply Nat.mul_comm.
Qed.

Lemma sub_val (x y : Lean.Nat) : val (Nat_sub x y) = val x - val y.
Proof.
  induction y as [|y IH].
  - rewrite Nat.sub_0_r. reflexivity.
  - change (val (Nat_pred (Nat_sub x y)) = val x - S (val y)).
    rewrite Nat.sub_succ_r, <- IH. destruct (Nat_sub x y); reflexivity.
Qed.

Print Assumptions pow_val.
Print Assumptions sub_val.
