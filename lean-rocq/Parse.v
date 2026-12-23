(** Compare the parser on all bytes, including points for which the
    curve equation has no solution. Use canonical representatives to
    compare affine coordinates across the two developments. *)
From Stdlib Require Import ZArith List Bool Setoid Morphisms.
Require Import VST.zlist.sublist.
Require Import fv521.Fe fv521.fe_field fv521.curve fv521.Schnorr fv521.Schnorr_props.
Require Import Imported Encoding WireConstants Codec.
Import ListNotations.
Local Open Scope Z_scope.

Definition point_bytes :=
  @WaystoneWire_pointBytes Z (list Z) lit Z.add Z.mul Z.div Z.modulo Z.pow
    [] octet (@app Z) Prop and (@ex Z) Z.le Z.lt (@eq Z) (@eq (list Z)).

Lemma cubic : forall x y,
  feq (y*y + 3*x) (x*x*x + b521) <-> on_curve (Aff x y).
Proof.
  intros x y. cbn [on_curve]. split; intro H.
  - transitivity (y*y + 3*x - 3*x); [ring | rewrite H; ring].
  - transitivity (y^2 + 3*x); [ring | rewrite H; ring].
Qed.

Theorem parse_iff : forall pk, Zlength pk = 66 -> bytes_ok pk ->
  ((exists P, decpoint pk = Some P) <-> point_bytes pk).
Proof.
  intros pk L B. unfold point_bytes, WaystoneWire_pointBytes, WaystoneWire_affine.
  rewrite prime_eq, coefficient_eq.
  change ((exists P, decpoint pk = Some P) <-> exists x y,
    ((0 <= x < p521) /\ (0 <= y < p521) /\ feq (y*y + 3*x) (x*x*x + b521)) /\
    wire_point x y = pk).
  split.
  - intros (P & D).
    destruct (decpoint_some _ _ L B D) as (H & I & E).
    exists (x_of P), (y_of P). rewrite point_eq. split; [| exact E].
    destruct P as [|x y]; [discriminate |].
    cbn [x_of y_of]. do 2 (split; [apply Z.mod_pos_bound, p521_pos|]).
    rewrite !feq_mod. apply cubic. exact H.
  - intros (x & y & (Hx & Hy & H) & E).
    apply cubic in H.
    destruct (decpoint_encpoint (Aff x y) H eq_refl) as (P & D & _).
    exists P. rewrite <- point_eq in D. cbn [x_of y_of] in D.
    rewrite (Z.mod_small _ _ Hx), (Z.mod_small _ _ Hy), E in D. exact D.
Qed.

Print Assumptions parse_iff.
