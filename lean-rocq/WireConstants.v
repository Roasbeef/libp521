From Stdlib Require Import List ZArith Lia String.
From LeanImport Require Lean.
Require Import fv521.Fe fv521.Sc fv521.curve fv521.Ecm fv521.Schnorr.
Require Import Imported Encoding.
Import ListNotations.
Local Open Scope Z_scope.

(** The importer represents a large natural by repeated doubling. Keep
    that binary structure while interpreting the literal as an integer. *)
Lemma lit_double : forall x, lit (Lean.double x) = 2 * lit x.
Proof.
  unfold lit. induction x as [|x IH].
  - reflexivity.
  - cbn [Lean.double Lean.nat_of_Nat]. rewrite !Nat2Z.inj_succ. lia.
Qed.

Lemma lit_succ : forall x, lit (Lean.Nat_succ x) = Z.succ (lit x).
Proof. intros. unfold lit. apply Nat2Z.inj_succ. Qed.

Fixpoint binary (p : positive) : Lean.Nat :=
  match p with
  | xH => Lean.Nat_succ (Lean.double Lean.Nat_zero)
  | xO q => Lean.double (binary q)
  | xI q => Lean.Nat_succ (Lean.double (binary q))
  end.

Lemma binary_value : forall p, lit (binary p) = Z.pos p.
Proof.
  induction p as [p IH|p IH|]; cbn [binary].
  - rewrite lit_succ, lit_double, IH. lia.
  - rewrite lit_double, IH. lia.
  - reflexivity.
Qed.

(** Compute the binary index from the syntax of an imported literal.
    Converting a 60-bit limb to unary would exhaust the checker. *)
Local Opaque lit Lean.double.

Ltac index_of t :=
  lazymatch t with
  | Lean.Nat_succ (Lean.double Lean.Nat_zero) => constr:(xH)
  | Lean.Nat_succ (Lean.double ?x) =>
      let q := index_of x in constr:(xI q)
  | Lean.double ?x =>
      let q := index_of x in constr:(xO q)
  end.

Ltac value_proof t :=
  lazymatch t with
  | lit ?n => let p := index_of n in constr:(binary_value p)
  | Z.add ?x ?y =>
      let a := value_proof x in let b := value_proof y in
      constr:(f_equal2 Z.add a b)
  | Z.mul ?x ?y =>
      let a := value_proof x in let b := value_proof y in
      constr:(f_equal2 Z.mul a b)
  end.

Ltac compare_limbs name :=
  unfold name, WaystoneWire_limb; cbv beta zeta;
  match goal with |- ?t = _ => let h := value_proof t in exact h end.

Lemma prime_eq : @WaystoneWire_prime Z lit Z.add Z.mul = p521.
Proof. compare_limbs WaystoneWire_prime. Qed.

Lemma order_eq : @WaystoneWire_order Z lit Z.add Z.mul = n521.
Proof. compare_limbs WaystoneWire_order. Qed.

Lemma coefficient_eq : @WaystoneWire_coefficient Z lit Z.add Z.mul = b521.
Proof. compare_limbs WaystoneWire_coefficient. Qed.

Lemma tag_value : @WaystoneWire_tagWord Z lit Z.add Z.mul = 0x7365637035323172312d7363686e6f72722f6368616c6c656e6765.
Proof. compare_limbs WaystoneWire_tagWord. Qed.

Lemma gx_eq : @WaystoneWire_gx Z lit Z.add Z.mul = gx521.
Proof. compare_limbs WaystoneWire_gx. Qed.

Lemma gy_eq : @WaystoneWire_gy Z lit Z.add Z.mul = gy521.
Proof. compare_limbs WaystoneWire_gy. Qed.

Definition wire_tag :=
  @WaystoneWire_tag Z (list Z) lit Z.add Z.mul Z.div Z.modulo [] octet (@app Z).

Lemma tag_eq : wire_tag = utf8 "secp521r1-schnorr/challenge"%string.
Proof.
  change (wide (Lean.Nat_of_nat 27) (@WaystoneWire_tagWord Z lit Z.add Z.mul) = utf8 "secp521r1-schnorr/challenge"%string).
  rewrite tag_value, wide_bytes. reflexivity.
Qed.

Print Assumptions order_eq.
Print Assumptions tag_eq.
