(** The strict propositions used for Lean proofs erase their witnesses.
    Open a quantified proposition only inside a strict goal. The final
    Rocq boolean lets us recover the ordinary proposition by cases. *)
From LeanImport Require Lean.
Require Import Concrete.

Inductive Holds (P : SProp) : Prop := holds : P -> Holds P.
Arguments holds {P} _.

Inductive Exposed (P : SProp) (Q : Prop) : Prop :=
  expose : (P -> Q) -> (Q -> P) -> Exposed P Q.
Arguments expose {P Q} _ _.

Lemma expose_and {P R : SProp} {Q S : Prop} :
  Exposed P Q -> Exposed R S -> Exposed (Lean.And P R) (Q /\ S).
Proof.
  intros [p q] [r s]. constructor.
  - intro H. split; [apply p, (Lean.left _ _ H) | apply r, (Lean.right _ _ H)].
  - intros [a b]. constructor; auto.
Qed.

Lemma expose_le (x y : Lean.Nat) :
    Exposed (Lean.Nat_le x y) (Lean.nat_of_Nat x <= Lean.nat_of_Nat y).
Proof.
  constructor; [|apply Lean.nat_le_Nat_le].
  intro H. apply Lean.Nat_le_nat_le. now rewrite !Lean.Nat2natid.
Qed.

Lemma expose_lt (x y : Lean.Nat) :
    Exposed (Nat_lt x y) (Lean.nat_of_Nat x < Lean.nat_of_Nat y).
Proof. apply (expose_le (Lean.Nat_succ x)). Qed.

Lemma expose_eq {X Y : Type} (f : X -> Y) (inj : forall x y, f x = f y -> x = y)
    (x y : X) : Exposed (Lean.eq x y) (f x = f y).
Proof.
  constructor.
  - intro H. now destruct H.
  - intro H. apply inj in H. destruct H. exact (Lean.eq_refl _).
Qed.

Lemma val_inj (x y : Lean.Nat) :
    Lean.nat_of_Nat x = Lean.nat_of_Nat y -> x = y.
Proof.
  intro H. apply (f_equal Lean.Nat_of_nat) in H. now rewrite !Lean.Nat2natid in H.
Qed.
Print Assumptions expose_le.
Print Assumptions expose_eq.
