(** The five witnesses describe Q, R and s. Check each condition on
    these same witnesses, including the exact bytes hashed for e. *)
From LeanImport Require Lean.
From Stdlib Require Import List Arith ZArith.
Require Import fv521.Fe fv521.curve.
Require Import NatDecision NatDigest AffineGroup Equivalence Concrete
  LeanNat LeanDivision LeanLists LeanWire Mirror LeanCodec LeanIntegers
  LeanGroup LeanDigest.

Local Abbreviation N := Lean.Nat.
Local Abbreviation val := Lean.nat_of_Nat.
Local Abbreviation words := (List_inst1 N).
Local Abbreviation cast := (Nat_cast_inst1 Int instNatCastInt).
Local Abbreviation lpair := P521_Waystone_Integral_aff.
Local Abbreviation lit := (@Datatypes.id N).

Definition lean_challenge :=
  @Concrete.WaystoneWire_challenge N words lit Nat_add Nat_mul
    (List_append_inst1 N) (List_foldl_inst3 N N) lean_digest lean_tag.

Local Opaque lean_digest natural_digest lean_tag natural_tag val.

Lemma lean_challenge_eq r q m :
  val (lean_challenge r q m) = natural_challenge (values r) (values q) (values m).
Proof.
  unfold lean_challenge, natural_challenge,
    Concrete.WaystoneWire_challenge, Imported.WaystoneWire_challenge.
  cbv beta zeta. fold lean_read natural_read.
  rewrite lean_read_eq, lean_digest_eq, !append_val.
  rewrite (lean_digest_eq lean_tag), lean_tag_eq. reflexivity.
Qed.

Definition lbase := lpair (cast (@Concrete.WaystoneWire_gx N lit Nat_add Nat_mul))
  (cast (@Concrete.WaystoneWire_gy N lit Nat_add Nat_mul)).

Lemma pt_base : pt lbase = wire_base.
Proof.
  unfold lbase, wire_base. rewrite pt_aff, !signed_cast, lean_gx, lean_gy, natural_gx, natural_gy.
  reflexivity.
Qed.

Definition claim pk m sig x y u v s : SProp :=
  Lean.And (lean_valid x y)
  (Lean.And (lean_valid u v)
  (Lean.And (Lean.Nat_le Lean.Nat_zero s)
  (Lean.And (Nat_lt s (@Concrete.WaystoneWire_order N lit Nat_add Nat_mul))
  (Lean.And (Lean.eq (lean_point x y) pk)
  (Lean.And (Lean.eq (lean_sig u v s) sig)
  (Lean.eq (lean_scale s lbase) (LeanGroup.lean_add (lpair (cast u) (cast v))
    (lean_scale (lean_challenge (lean_point u v) pk m) (lpair (cast x) (cast y)))))))))).

Local Opaque lean_point lean_sig lean_scale LeanGroup.lean_add lean_valid.

Lemma claim_equiv pk m sig x y u v s :
  Exposed (claim pk m sig x y u v s) (witnessed (values pk) (values m) (values sig)
    (val x) (val y) (val u) (val v) (val s)).
Proof.
  unfold claim, witnessed. repeat apply expose_and.
  - apply lean_valid_eq.
  - apply lean_valid_eq.
  - apply (expose_le Lean.Nat_zero s).
  - rewrite <- lean_order. apply expose_lt.
  - rewrite <- lean_point_eq. apply (expose_eq values values_inj).
  - rewrite <- lean_sig_eq. apply (expose_eq values values_inj).
  - pose proof (expose_eq pt pt_inj (lean_scale s lbase) (LeanGroup.lean_add
      (lpair (cast u) (cast v))
      (lean_scale (lean_challenge (lean_point u v) pk m) (lpair (cast x) (cast y))))) as H.
    rewrite pt_add_eq, !pt_scale, pt_base, !pt_aff, !signed_cast, lean_challenge_eq,
      lean_point_eq in H. exact H.
Qed.

Definition claims pk m sig :=
  Exists N (fun x => Exists N (fun y => Exists N (fun u => Exists N (fun v =>
    Exists N (fun s => claim pk m sig x y u v s))))).

Local Transparent lean_tag lean_point lean_sig lean_scale LeanGroup.lean_add lean_valid.
Local Opaque Concrete.WaystoneGroup_scale Concrete.WaystoneGroup_add Concrete.WaystoneWire_challenge
  Concrete.WaystoneHash_digest Nat_mod Nat_pow Concrete.WaystoneWire_gx Concrete.WaystoneWire_gy
  Concrete.WaystoneWire_point Concrete.WaystoneWire_signature Concrete.WaystoneWire_tag
  Concrete.WaystoneWire_bigEndian Concrete.WaystoneWire_affine Concrete.WaystoneWire_order.

(** This equality checks that we used the actual imported rule, including
    all its arguments, when writing the witness predicate above. *)
Lemma imported_is_claims : P521_Waystone_Refinement_concrete = claims.
Proof.
  cbv beta zeta delta [P521_Waystone_Refinement_concrete WaystoneDecision_accepts].
  rewrite <- lean_digest_arg. reflexivity.
Qed.

Local Transparent val.
Local Opaque natural_decision natural_point natural_sig natural_scale
  natural_challenge parsedVerify witnessed.

Lemma to_imported pk m sig :
    natural_decision (values pk) (values m) (values sig) -> claims pk m sig.
Proof.
  intro A. destruct (proj1 (natural_coords _ _ _) A) as (x & y & u & v & s & H).
  unfold claims.
  refine (Exists_intro _ _ (Lean.Nat_of_nat x) _).
  refine (Exists_intro _ _ (Lean.Nat_of_nat y) _).
  refine (Exists_intro _ _ (Lean.Nat_of_nat u) _).
  refine (Exists_intro _ _ (Lean.Nat_of_nat v) _).
  refine (Exists_intro _ _ (Lean.Nat_of_nat s) _).
  destruct (claim_equiv pk m sig (Lean.Nat_of_nat x) (Lean.Nat_of_nat y)
    (Lean.Nat_of_nat u) (Lean.Nat_of_nat v) (Lean.Nat_of_nat s)) as [_ lift].
  apply lift. now rewrite !Lean.nat2Natid.
Qed.

(** The witnesses live in SProp. To prove that the Rocq boolean is true,
    rule out false inside SProp, where we can open the witnesses. Only
    the empty proposition has to cross back into Prop. *)
Inductive never : SProp := .
Lemma no_claim pk m sig :
    ~ natural_decision (values pk) (values m) (values sig) -> claims pk m sig -> never.
Proof.
  intros hn [x [y [u [v [s H]]]]]. destruct (claim_equiv pk m sig x y u v s) as [extract _].
  assert (bad : Logic.False).
  { apply hn. apply (proj2 (natural_coords _ _ _)). exists (val x), (val y), (val u), (val v), (val s).
    exact (extract H). }
  destruct bad.
Qed.

Definition impossible (h : never) : Logic.False.
Proof. destruct h. Defined.

Theorem imported_iff (pk m sig : list nat) :
    length pk = 66%nat -> length sig = 131%nat ->
    Forall (fun b => (b < 256)%nat) pk -> Forall (fun b => (b < 256)%nat) m ->
    Forall (fun b => (b < 256)%nat) sig ->
    (parsedVerify (map Z.of_nat pk) (map Z.of_nat m) (map Z.of_nat sig) = true <->
      Holds (P521_Waystone_Refinement_concrete (from_values pk) (from_values m) (from_values sig))).
Proof.
  intros K S X M Y.
  pose proof (parsed_natural_iff pk m sig K S X M Y) as H. rewrite imported_is_claims.
  split.
  - intro t. apply holds, to_imported. rewrite !values_from_values. exact (proj1 H t).
  - intros [C]. destruct (parsedVerify _ _ _) eqn:E; [reflexivity|].
    exfalso. apply impossible. eapply no_claim; [|exact C].
    rewrite !values_from_values. intro n. exact (Bool.diff_false_true (proj2 H n)).
Qed.
Print Assumptions imported_is_claims.
Print Assumptions imported_iff.
