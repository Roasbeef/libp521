(** The host uses integers for both indices and words. Coercion to a
    word, addition, complement and left shift all keep the low 32 bits.
    An index passed to a shift is always a fixed constant below 32. *)
From Stdlib Require Import List ZArith Lia.
Require Import VST.zlist.sublist.
Require Import fv521.Fe fv521.conv_b66_lemmas fv521.Sha256.
Import ListNotations.
Local Open Scope Z_scope.

Definition word32 (x : Z) := x mod 2 ^ 32.
Definition inv32 (x : Z) := word32 (Z.lnot x).
Definition shl32 (x n : Z) := word32 (Z.shiftl x n).
Definition push32 (w : list Z) (x : Z) := w ++ [x].
Definition get32 (w : list Z) (i : Z) := Znth i w.
Definition tabulate32 (n : Z) (f : Z -> Z) :=
  map (fun i => f (Z.of_nat i)) (seq 0 (Z.to_nat n)).
Definition zip32 (f : Z -> Z -> Z) (s t : list Z) :=
  map (fun xy => f (fst xy) (snd xy)) (combine s t).
Definition fold32 (f : list Z -> Z -> list Z) (b w : list Z) := fold_left f w b.
Definition slice (bs : list Z) (i j : Z) :=
  firstn (Z.to_nat (j - i)) (skipn (Z.to_nat i) bs).

Fixpoint run32 (n : nat) (i : Z) (f : list Z -> Z -> list Z) (s : list Z) :=
  match n with
  | O => s
  | S k => run32 k (i + 1) f (f s i)
  end.
Definition loop32 (i j : Z) := run32 (Z.to_nat (j - i)) i.

Lemma inv32_mask : forall x y, 0 <= y < 2 ^ 32 ->
    Z.land (inv32 x) y = Z.land (Z.lnot x) y.
Proof.
  intros x y Hy. unfold inv32, word32.
  rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc.
  rewrite (Z.land_comm (Z.ones 32)), Z.land_ones by lia.
  rewrite Z.mod_small by exact Hy. reflexivity.
Qed.

Lemma maj32 : forall a b c,
    Z.lxor (Z.lxor (Z.land a b) (Z.land b c)) (Z.land c a) = Maj a b c.
Proof.
  intros. unfold Maj. rewrite !Z.lxor_assoc, (Z.land_comm c a).
  rewrite (Z.lxor_comm (Z.land b c)). reflexivity.
Qed.

Lemma add32_reverse : forall a b c d,
  sha256_add (sha256_add (sha256_add a b) c) d =
  sha256_add (sha256_add (sha256_add d c) b) a.
Proof.
  intros. unfold sha256_add. rewrite !Zplus_mod_idemp_l.
  rewrite <- !Z.add_assoc, !Zplus_mod_idemp_l. f_equal. ring.
Qed.

Lemma pad32_zeros : forall n, (119 - n mod 64) mod 64 = (55 - n) mod 64.
Proof.
  intros. rewrite Zminus_mod_idemp_r.
  replace (119 - n) with ((55 - n) + 1 * 64) by lia.
  apply Z.mod_add. lia.
Qed.

Lemma pad32_range : forall m, Forall (fun x => 0 <= x < 256) m ->
    Forall (fun x => 0 <= x < 256) (sha256_pad m).
Proof.
  intros m Hm. unfold sha256_pad. rewrite !Forall_app.
  repeat split; [assumption | constructor; [lia | constructor] |
    apply Forall_repeat; lia | apply be_bytes_range].
Qed.

Lemma words32_length : forall n bs, Zlength (sha256_words n bs) = Z.of_nat n.
Proof.
  induction n as [|n IH]; intros bs; [reflexivity|].
  cbn [sha256_words]. rewrite Zlength_cons, IH. lia.
Qed.

Lemma extend32_length : forall n w,
  Zlength (sha256_W_extend n w) = Z.of_nat n + Zlength w.
Proof.
  induction n as [|n IH]; intros w; [reflexivity|].
  cbn [sha256_W_extend]. rewrite IH, Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma schedule32_length : forall bs, Zlength (sha256_schedule bs) = 64.
Proof.
  intros. unfold sha256_schedule. rewrite extend32_length, words32_length. reflexivity.
Qed.

Lemma parse32 : forall bs, Forall (fun x => 0 <= x < 256) bs ->
  word32 (be_val (firstn 4 bs)) = be_val (firstn 4 bs).
Proof.
  intros bs Hbs. apply Z.mod_small.
  pose proof (be_val_range _ (Forall_firstn _ _ 4 _ Hbs)) as H.
  split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 H)|].
  change (256 ^ Zlength (firstn 4 bs) <= 256 ^ 4).
  apply Z.pow_le_mono_r; [lia|]. rewrite Zlength_correct, length_firstn. lia.
Qed.

Lemma read32 : forall n i bs, Forall (fun x => 0 <= x < 256) bs ->
  map (fun j => word32 (be_val (slice bs (4 * Z.of_nat j) (4 * Z.of_nat j + 4))))
    (seq i n) = sha256_words n (skipn (4 * i) bs).
Proof.
  induction n as [|n IH]; intros i bs Hbs; [reflexivity|].
  cbn [seq map sha256_words]. f_equal.
  - unfold slice. replace (4 * Z.of_nat i + 4 - 4 * Z.of_nat i) with 4 by lia.
    rewrite Z2Nat.inj_mul by lia. rewrite Nat2Z.id.
    apply parse32, Forall_skipn, Hbs.
  - rewrite skipn_skipn. replace (4 * i + 4)%nat with (4 * S i)%nat by lia.
    apply IH. assumption.
Qed.

(** The same unsigned complement as the Lean host's UInt32.toNat_not. *)
Lemma inv32_unsigned : forall x, 0 <= x < 2 ^ 32 ->
    inv32 x = 2 ^ 32 - 1 - x.
Proof.
  intros x Hx. unfold inv32, word32, Z.lnot.
  rewrite <- (Z.mod_add (Z.pred (-x)) 1 (2^32)) by lia.
  rewrite Z.mod_small by lia. lia.
Qed.
