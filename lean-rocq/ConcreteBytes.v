(** The C contracts give each byte an integer value. Nonnegative byte
    values survive conversion to the lists expected by the imported rule. *)
From Stdlib Require Import List ZArith.
Require Import VST.zlist.sublist.
Require Import Equivalence ByteLists NatDecision LeanDecision.
Local Open Scope Z_scope.

Definition imported_bytes (xs : list Z) := LeanLists.from_values (map Z.to_nat xs).

Definition concrete_bytes (pk m sig : list Z) :=
  Mirror.Holds (Concrete.P521_Waystone_Refinement_concrete
    (imported_bytes pk) (imported_bytes m) (imported_bytes sig)).

Local Opaque concrete_bytes accepted_bytes parsedVerify.
Theorem parsed_concrete_iff : forall pk m sig,
  Zlength pk = 66 -> Forall (fun b => 0 <= b < 256) pk ->
  Zlength sig = 131 -> Forall (fun b => 0 <= b < 256) sig ->
  Forall (fun b => 0 <= b < 256) m ->
  (parsedVerify pk m sig = true <-> concrete_bytes pk m sig).
Proof.
  intros pk m sig Lp Bp Ls Bs Bm.
  pose proof (imported_iff (map Z.to_nat pk) (map Z.to_nat m) (map Z.to_nat sig)
    ltac:(rewrite int_bytes_length, Lp; reflexivity)
    ltac:(rewrite int_bytes_length, Ls; reflexivity)
    (int_bytes_range _ Bp) (int_bytes_range _ Bm) (int_bytes_range _ Bs)) as H.
  rewrite !int_bytes_roundtrip in H by assumption. exact H.
Qed.

Print Assumptions parsed_concrete_iff.
