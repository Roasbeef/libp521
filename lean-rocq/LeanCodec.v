(** Check that the imported encodings preserve every byte, and that
    the four canonical coordinates determine the same curve equation. *)
From LeanImport Require Lean.
From Stdlib Require Import List Arith ZArith.
Require Import NatDecision NatDigest Concrete LeanNat LeanDivision LeanLists LeanWire Mirror.
Import ListNotations.
Local Abbreviation N := Lean.Nat.
Local Abbreviation val := Lean.nat_of_Nat.
Local Abbreviation words := (List_inst1 N).
Local Abbreviation lit := (@Datatypes.id N).
Local Abbreviation empty := (List_nil_inst1 N).
Local Abbreviation single := (fun x => List_cons_inst1 N x empty).
Local Abbreviation cat := (List_append_inst1 N).

Local Opaque val.
Ltac lift_constant cname rname :=
  unfold cname, rname, Concrete.WaystoneWire_limb, Imported.WaystoneWire_limb;
  cbv beta zeta; repeat first [rewrite add_val | rewrite mul_val]; reflexivity.

Lemma lean_prime : val (@WaystoneWire_prime N lit Nat_add Nat_mul) =
    @Imported.WaystoneWire_prime nat val Nat.add Nat.mul.
Proof. lift_constant WaystoneWire_prime Imported.WaystoneWire_prime. Qed.

Lemma lean_order : val (@WaystoneWire_order N lit Nat_add Nat_mul) =
    @Imported.WaystoneWire_order nat val Nat.add Nat.mul.
Proof. lift_constant WaystoneWire_order Imported.WaystoneWire_order. Qed.

Lemma lean_coefficient : val (@WaystoneWire_coefficient N lit Nat_add Nat_mul) =
    @Imported.WaystoneWire_coefficient nat val Nat.add Nat.mul.
Proof. lift_constant WaystoneWire_coefficient Imported.WaystoneWire_coefficient. Qed.

Lemma lean_gx : val (@WaystoneWire_gx N lit Nat_add Nat_mul) =
    @Imported.WaystoneWire_gx nat val Nat.add Nat.mul.
Proof. lift_constant WaystoneWire_gx Imported.WaystoneWire_gx. Qed.

Lemma lean_gy : val (@WaystoneWire_gy N lit Nat_add Nat_mul) =
    @Imported.WaystoneWire_gy nat val Nat.add Nat.mul.
Proof. lift_constant WaystoneWire_gy Imported.WaystoneWire_gy. Qed.

Definition lean_tag :=
  @WaystoneWire_tag N words lit Nat_add Nat_mul Nat_div Nat_mod empty single cat.

Lemma lean_tag_eq : values lean_tag = natural_tag.
Proof.
  unfold lean_tag, natural_tag, WaystoneWire_tag, Imported.WaystoneWire_tag.
  fold lean_encode natural_encode. rewrite lean_encode_eq. apply f_equal.
  lift_constant WaystoneWire_tagWord Imported.WaystoneWire_tagWord.
Qed.

Definition lean_point :=
  @WaystoneWire_point N words lit Nat_add Nat_mul Nat_div Nat_mod Nat_pow empty single cat.
Definition lean_sig :=
  @WaystoneWire_signature N words lit Nat_add Nat_mul Nat_div Nat_mod Nat_pow empty single cat.

Ltac lift_encoding :=
  unfold WaystoneWire_pointHeader, WaystoneWire_low, WaystoneWire_splitAt,
    Imported.WaystoneWire_pointHeader, Imported.WaystoneWire_low, Imported.WaystoneWire_splitAt;
  fold lean_encode natural_encode; rewrite !append_val, !lean_encode_eq; cbn [values];
  repeat first [rewrite add_val | rewrite mul_val | rewrite div_val |
                rewrite mod_val | rewrite pow_val]; reflexivity.

Lemma lean_point_eq x y : values (lean_point x y) = natural_point (val x) (val y).
Proof.
  unfold lean_point, natural_point, WaystoneWire_point, Imported.WaystoneWire_point.
  lift_encoding.
Qed.

Lemma lean_sig_eq x y s : values (lean_sig x y s) = natural_sig (val x) (val y) (val s).
Proof.
  unfold lean_sig, natural_sig, WaystoneWire_signature, WaystoneWire_scalarHeader,
    Imported.WaystoneWire_signature, Imported.WaystoneWire_scalarHeader.
  lift_encoding.
Qed.

Definition lean_valid :=
  @WaystoneWire_affine N lit Nat_add Nat_mul Nat_mod SProp Lean.And Lean.Nat_le
    Nat_lt (@Lean.eq N).

Local Opaque WaystoneWire_prime WaystoneWire_coefficient
  Imported.WaystoneWire_prime Imported.WaystoneWire_coefficient.

Lemma lean_valid_eq x y : Exposed (lean_valid x y) (natural_valid (val x) (val y)).
Proof.
  unfold lean_valid, natural_valid, WaystoneWire_affine, Imported.WaystoneWire_affine.
  cbv beta zeta.
  repeat apply expose_and.
  - apply expose_le.
  - rewrite <- lean_prime. apply expose_lt.
  - apply expose_le.
  - rewrite <- lean_prime. apply expose_lt.
  - rewrite <- lean_prime, <- lean_coefficient.
    repeat first [rewrite <- mod_val | rewrite <- add_val | rewrite <- mul_val].
    apply (expose_eq val val_inj).
Qed.
Print Assumptions lean_valid_eq.
Print Assumptions lean_sig_eq.
