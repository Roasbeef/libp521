(** Follow the imported Lean functions from their constructors to the
    natural byte lists consumed by the Rocq verifier. *)
From LeanImport Require Lean.
From Stdlib Require Import List Arith.
Require Import NatDigest Concrete LeanNat LeanDivision LeanLists.
Import ListNotations.
Local Abbreviation val := Lean.nat_of_Nat.
Local Abbreviation words := (List_inst1 Lean.Nat).
Local Abbreviation empty := (List_nil_inst1 Lean.Nat).
Local Abbreviation single := (fun x => List_cons_inst1 Lean.Nat x empty).
Local Abbreviation cat := (List_append_inst1 Lean.Nat).

Definition lean_encode := @WaystoneWire_bigEndian Lean.Nat words
  (@Datatypes.id Lean.Nat) Nat_div Nat_mod empty single cat.
Definition lean_read := @WaystoneWire_readInt Lean.Nat words
  (@Datatypes.id Lean.Nat) Nat_add Nat_mul (List_foldl_inst3 Lean.Nat Lean.Nat).

Lemma lean_encode_eq : forall w x,
    values (lean_encode w x) = natural_encode w (val x).
Proof.
  induction w as [|w IH]; intro x; [reflexivity|].
  change (values (cat (lean_encode w (Nat_div x (Lean.Nat_of_nat 256)))
              (single (Nat_mod x (Lean.Nat_of_nat 256)))) =
          natural_encode w (val x / 256) ++ [val x mod 256]).
  rewrite append_val, IH, div_val. cbn [values]. rewrite mod_val. reflexivity.
Qed.

Lemma lean_read_eq : forall xs,
    val (lean_read xs) = natural_read (values xs).
Proof.
  intro xs. unfold lean_read, natural_read, WaystoneWire_readInt, Imported.WaystoneWire_readInt.
  apply (foldl_rel (fun a b => val a = b)); [|reflexivity].
  intros a b x H. rewrite add_val, mul_val, H. reflexivity.
Qed.
Print Assumptions lean_encode_eq.
Print Assumptions lean_read_eq.
