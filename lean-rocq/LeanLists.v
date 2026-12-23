(** Both list types preserve order and length. The hash also needs the
    exact default for an out-of-range lookup and the order of each fold. *)
From Stdlib Require Import List PeanoNat.
From LeanImport Require Lean.
Require Import Concrete LeanNat.
Import ListNotations.

Local Abbreviation word := Lean.Nat.
Local Abbreviation val := Lean.nat_of_Nat.
Local Abbreviation words := (List_inst1 word).
Local Abbreviation empty := (List_nil_inst1 word).
Local Abbreviation push := (List_cons_inst1 word).

Fixpoint values (xs : words) : list nat :=
  match xs with
  | List_nil_inst1 _ => []
  | List_cons_inst1 _ x xt => val x :: values xt
  end.

Fixpoint from_values (xs : list nat) : words :=
  match xs with
  | [] => empty
  | x :: xt => push (Lean.Nat_of_nat x) (from_values xt)
  end.

Scheme words_ind := Induction for List_inst1 Sort Prop.

Lemma values_from_values : forall xs, values (from_values xs) = xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [values from_values]. now rewrite Lean.nat2Natid, IH.
Qed.

Lemma from_values_values : forall xs, from_values (values xs) = xs.
Proof.
  induction xs as [|x xs IH] using words_ind; [reflexivity|].
  cbn [values from_values]. now rewrite Lean.Nat2natid, IH.
Qed.

Lemma values_inj : forall xs ys, values xs = values ys -> xs = ys.
Proof.
  intros xs ys H. apply (f_equal from_values) in H.
  now rewrite !from_values_values in H.
Qed.

Lemma append_val : forall xs ys,
  values (List_append_inst1 word xs ys) = values xs ++ values ys.
Proof.
  induction xs as [|x xs IH] using words_ind; intro ys; [reflexivity|].
  change (val x :: values (List_append_inst1 word xs ys) =
          val x :: (values xs ++ values ys)).
  now rewrite IH.
Qed.

Lemma foldl_rel {A B : Type} (R : A -> B -> Prop)
    (f : A -> word -> A) (g : B -> nat -> B)
    (step : forall a b x, R a b -> R (f a x) (g b (val x))) :
    forall xs a b, R a b ->
      R (List_foldl_inst3 A word f a xs) (fold_left g (values xs) b).
Proof.
  induction xs as [|x xs IH] using words_ind; intros a b H; [exact H|].
  exact (IH (f a x) (g b (val x)) (step a b x H)).
Qed.

Lemma length_val : forall xs,
  val (List_length_inst1 word xs) = length (values xs).
Proof.
  induction xs as [|x xs IH] using words_ind; [reflexivity|].
  exact (f_equal S IH).
Qed.

Lemma drop_val : forall n xs,
  values (List_drop_inst1 word n xs) = skipn (val n) (values xs).
Proof.
  induction n as [|n IH]; intros [|x xs]; try reflexivity.
  exact (IH xs).
Qed.

Lemma take_val : forall n xs,
  values (List_take_inst1 word n xs) = firstn (val n) (values xs).
Proof.
  induction n as [|n IH]; intros [|x xs]; try reflexivity.
  exact (f_equal (cons (val x)) (IH xs)).
Qed.

Lemma replicate_val : forall n x,
  values (List_replicate_inst1 word n x) = repeat (val x) (val n).
Proof.
  induction n as [|n IH]; intro x; [reflexivity|].
  exact (f_equal (cons (val x)) (IH x)).
Qed.

Lemma lookup_val : forall xs i,
  val (Option_getD_inst1 word
    (List_head__q_inst1 word (List_drop_inst1 word i xs)) Lean.Nat_zero) =
  nth (val i) (values xs) 0.
Proof.
  intros xs i. revert xs.
  induction i as [|i IH]; intros [|x xs]; try reflexivity.
  exact (IH xs).
Qed.

Lemma zipWith_val (f : word -> word -> word) (g : nat -> nat -> nat)
    (step : forall x y, val (f x y) = g (val x) (val y)) :
    forall xs ys,
    values (List_zipWith_inst7 word word word f xs ys) =
      map (fun xy => g (Datatypes.fst xy) (Datatypes.snd xy)) (combine (values xs) (values ys)).
Proof.
  induction xs as [|x xs IH] using words_ind; intros [|y ys]; try reflexivity.
  exact (f_equal2 (@cons nat) (step x y) (IH ys)).
Qed.

Lemma map_val (f : word -> word) (g : nat -> nat)
    (step : forall x, val (f x) = g (val x)) : forall xs,
    values (List_map_inst3 word word f xs) = map g (values xs).
Proof.
  induction xs as [|x xs IH] using words_ind; [reflexivity|].
  exact (f_equal2 (@cons nat) (step x) IH).
Qed.

Lemma range_val : forall n, values (List_range n) = seq 0 (val n).
Proof.
  assert (H : forall n xs,
      values (List_range_loop n xs) = seq 0 (val n) ++ values xs).
  { induction n as [|n IH]; intro xs; [reflexivity|].
    change (values (List_range_loop n (push n xs)) = seq 0 (S (val n)) ++ values xs).
    now rewrite IH, seq_S, <- app_assoc. }
  intro n. unfold List_range. rewrite H. apply app_nil_r.
Qed.

Lemma tabulate_val (n : word) (f : word -> word) (g : nat -> nat)
    (step : forall x, val (f x) = g (val x)) :
    values (List_map_inst3 word word f (List_range n)) = map g (seq 0 (val n)).
Proof. now rewrite (map_val f g step), range_val. Qed.

Lemma range_from_val : forall n i,
    values (List_range' i n (Lean.Nat_succ Lean.Nat_zero)) = seq (val i) (val n).
Proof.
  induction n as [|n IH]; intro i; [reflexivity|].
  exact (f_equal (cons (val i)) (IH (Lean.Nat_succ i))).
Qed.

Lemma loop_rel {B : Type} (R : words -> B -> Prop)
    (f : words -> word -> words) (g : B -> nat -> B)
    (step : forall a b x, R a b -> R (f a x) (g b (val x))) :
    forall i j a b, R a b ->
      R (P521_Waystone_ListHash_loop i j f a)
        (fold_left g (seq (val i) (val j - val i)) b).
Proof.
  intros i j a b H.
  rewrite <- sub_val, <- range_from_val.
  exact (foldl_rel R f g step _ a b H).
Qed.
