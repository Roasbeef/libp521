(** Keep infinity separate from finite pairs when relating addition
    and scalar multiplication to the signed affine model. *)
From LeanImport Require Lean.
From Stdlib Require Import ZArith.
Require Import fv521.Fe fv521.fe_field fv521.curve.
Require Import NatDecision AffineGroup Concrete LeanNat LeanIntegers.

Local Abbreviation Raw := P521_Waystone_Integral_Raw.
Local Abbreviation cast := (Nat_cast_inst1 Int instNatCastInt).
Local Abbreviation infinity := (Option_none_inst1 (Prod_inst3 Int Int)).

Definition lean_tangent :=
  @Concrete.WaystoneGroup_tangent Int Raw cast Int_sub Int_mul
    P521_Waystone_Refinement_cdiv infinity P521_Waystone_Integral_aff
    P521_Waystone_Integral_ifEq.

Definition lean_add :=
  @Concrete.WaystoneGroup_add Int Raw cast Int_sub Int_mul
    P521_Waystone_Refinement_cdiv infinity P521_Waystone_Integral_aff
    P521_Waystone_Integral_view P521_Waystone_Integral_ifEq.

Definition lean_scale :=
  @Concrete.WaystoneGroup_scale Int Raw cast Int_sub Int_mul
    P521_Waystone_Refinement_cdiv infinity P521_Waystone_Integral_aff
    P521_Waystone_Integral_view P521_Waystone_Integral_ifEq Lean.Nat
    P521_Waystone_Integral_iter.

Local Ltac transport_slope :=
  rewrite pt_aff;
  repeat first [rewrite signed_sub | rewrite signed_mul | rewrite signed_cdiv];
  reflexivity.

Lemma pt_tangent x y :
  pt (lean_tangent x y) =
    @Imported.WaystoneGroup_tangent Z point Encoding.lit Z.sub Z.mul
      fdiv Inf aff branch (signed x) (signed y).
Proof.
  unfold lean_tangent, Concrete.WaystoneGroup_tangent. cbv beta zeta.
  rewrite pt_ifEq. transport_slope.
Qed.

Lemma pt_add_eq P Q : pt (lean_add P Q) = wire_add (pt P) (pt Q).
Proof.
  unfold lean_add, wire_add, Concrete.WaystoneGroup_add, Imported.WaystoneGroup_add.
  apply pt_view. intros x y. apply pt_view. intros u v.
  fold lean_tangent. cbv beta zeta.
  rewrite !pt_ifEq, pt_tangent. transport_slope.
Qed.

Lemma pt_scale n P :
  pt (lean_scale n P) = natural_scale (Lean.nat_of_Nat n) (pt P).
Proof.
  change (pt (P521_Waystone_Integral_iter (lean_add P) infinity n) =
    Nat.iter (Lean.nat_of_Nat n) (wire_add (pt P)) (pt infinity)).
  apply pt_iter. apply pt_add_eq.
Qed.

Print Assumptions pt_tangent.
Print Assumptions pt_add_eq.
Print Assumptions pt_scale.
