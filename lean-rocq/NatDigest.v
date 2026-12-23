(** Interpret the exported hash on natural words and lists, as in
    WaystoneListHash.lean. Mapping each element to Z commutes with
    the complete hash, including every iteration of each loop. *)
From Stdlib Require Import List ZArith Lia.
From LeanImport Require Lean.
Require Import VST.zlist.sublist.
Require Import fv521.Sha256.
Require Import Imported Encoding HashOps HashBridge NatHash.
Import ListNotations.

Definition natural_encode := @WaystoneWire_bigEndian nat (list nat)
  Lean.nat_of_Nat Nat.div Nat.modulo [] (fun x => [x]) (@app nat).
Definition natural_read := @WaystoneWire_readInt nat (list nat)
  Lean.nat_of_Nat Nat.add Nat.mul (fun f z bs => fold_left f bs z).
Definition natural_word (x : nat) := x mod 2^32.
Definition natural_add (x y : nat) := natural_word (x+y).
Definition natural_inv (x : nat) := 2^32 - 1 - x.
Definition natural_shl (x n : nat) := natural_word (Nat.shiftl x n).
Definition natural_repeat (n x : nat) := repeat x n.
Definition natural_slice (bs : list nat) (i j : nat) := firstn (j-i) (skipn i bs).
Definition natural_push (w : list nat) (x : nat) := w ++ [x].
Definition natural_get (w : list nat) (i : nat) := nth i w 0.
Definition natural_tabulate (n : nat) (f : nat -> nat) := map f (seq 0 n).
Definition natural_zip (f : nat -> nat -> nat) (s t : list nat) :=
  map (fun xy => f (fst xy) (snd xy)) (combine s t).
Definition natural_fold (f : list nat -> nat -> list nat) (b w : list nat) :=
  fold_left f w b.
Definition natural_loop (i j : nat) (f : list nat -> nat -> list nat) (s : list nat) :=
  fold_left f (seq i (j-i)) s.

Definition natural_digest :=
  @WaystoneHash_digest nat nat (list nat) (list nat)
    Lean.nat_of_Nat Nat.add Nat.sub Nat.mul Nat.div Nat.modulo natural_word (@id nat)
    natural_add Nat.lxor Nat.land Nat.lor natural_inv Nat.shiftr natural_shl
    (@length nat) [] (@app nat) natural_repeat natural_slice natural_read natural_encode
    [] natural_push natural_get natural_tabulate natural_zip natural_fold natural_loop.

(** Each natural bit is the corresponding bit of the nonnegative integer. *)
Lemma natural_testbit : forall x i,
  Z.testbit (Z.of_nat x) (Z.of_nat i) = Nat.testbit x i.
Proof.
  intros x i. rewrite Z.testbit_eqb by lia. rewrite Nat.testbit_eqb.
  change ((Z.of_nat x / Z.of_nat 2 ^ Z.of_nat i mod Z.of_nat 2 =? Z.of_nat 1)%Z = ((x / 2 ^ i) mod 2 =? 1)).
  rewrite <- Nat2Z.inj_pow, <- Nat2Z.inj_div, <- Nat2Z.inj_mod.
  destruct (Nat.eqb_spec ((x / 2 ^ i) mod 2) 1).
  - apply Z.eqb_eq. now f_equal.
  - apply Z.eqb_neq. lia.
Qed.

Ltac natural_bits nat_spec z_spec :=
  let i := fresh in intros x y; apply Z.bits_inj; intro i;
  destruct (Z_lt_dec i 0);
  [rewrite !Z.testbit_neg_r by assumption; reflexivity |
   replace i with (Z.of_nat (Z.to_nat i)) by lia;
   rewrite z_spec, !natural_testbit, nat_spec; reflexivity].

Lemma natural_lxor_eq : forall x y,
  Z.of_nat (Nat.lxor x y) = Z.lxor (Z.of_nat x) (Z.of_nat y).
Proof. natural_bits Nat.lxor_spec Z.lxor_spec. Qed.

Lemma natural_land_eq : forall x y,
  Z.of_nat (Nat.land x y) = Z.land (Z.of_nat x) (Z.of_nat y).
Proof. natural_bits Nat.land_spec Z.land_spec. Qed.

Lemma natural_lor_eq : forall x y,
  Z.of_nat (Nat.lor x y) = Z.lor (Z.of_nat x) (Z.of_nat y).
Proof. natural_bits Nat.lor_spec Z.lor_spec. Qed.

Lemma natural_shr_eq : forall x n,
  Z.of_nat (Nat.shiftr x n) = Z.shiftr (Z.of_nat x) (Z.of_nat n).
Proof.
  intros. rewrite Nat.shiftr_div_pow2, Z.shiftr_div_pow2 by lia.
  rewrite Nat2Z.inj_div, Nat2Z.inj_pow. reflexivity.
Qed.

Lemma natural_word_eq : forall x, Z.of_nat (natural_word x) = word32 (Z.of_nat x).
Proof.
  intros. unfold natural_word, word32.
  rewrite Nat2Z.inj_mod, Nat2Z.inj_pow. reflexivity.
Qed.

Lemma natural_shl_eq : forall x n,
  Z.of_nat (natural_shl x n) = shl32 (Z.of_nat x) (Z.of_nat n).
Proof.
  intros. unfold natural_shl, shl32.
  rewrite natural_word_eq, Nat.shiftl_mul_pow2, Z.shiftl_mul_pow2 by lia.
  rewrite Nat2Z.inj_mul, Nat2Z.inj_pow. reflexivity.
Qed.

Lemma natural_inv_eq : forall x, Z.of_nat (natural_inv x) = invN (Z.of_nat x).
Proof.
  intros. unfold natural_inv, invN. rewrite <- subN_eq.
  rewrite Nat2Z.inj_sub by (apply Nat.neq_0_lt_0; apply Nat.pow_nonzero; lia).
  rewrite Nat2Z.inj_pow. reflexivity.
Qed.

Lemma natural_add_eq : forall x y,
  Z.of_nat (natural_add x y) = sha256_add (Z.of_nat x) (Z.of_nat y).
Proof. intros. unfold natural_add. rewrite natural_word_eq, Nat2Z.inj_add. reflexivity. Qed.

Lemma natural_encode_eq : forall w x,
  map Z.of_nat (natural_encode w x) = wide w (Z.of_nat x).
Proof.
  induction w as [|w IH]; intros x; [reflexivity|].
  change (map Z.of_nat (natural_encode w (x/256) ++ [x mod 256]) =
    wide w (Z.of_nat x / 256)%Z ++ [(Z.of_nat x mod 256)%Z]).
  rewrite map_app, IH, Nat2Z.inj_div. cbn [map]. rewrite Nat2Z.inj_mod. reflexivity.
Qed.

Lemma natural_read_eq : forall bs, Z.of_nat (natural_read bs) = hash_read (map Z.of_nat bs).
Proof.
  assert (H : forall bs z,
    Z.of_nat (fold_left (fun x y => x*256+y) bs z) =
    fold_left (fun x y => (x*256+y)%Z) (map Z.of_nat bs) (Z.of_nat z)).
  { induction bs as [|b bs IH]; intros z; [reflexivity|].
    cbn [map fold_left]. rewrite IH, Nat2Z.inj_add, Nat2Z.inj_mul. reflexivity. }
  intro bs. exact (H bs 0).
Qed.

Lemma natural_push_eq : forall w x,
  map Z.of_nat (natural_push w x) = push32 (map Z.of_nat w) (Z.of_nat x).
Proof. intros. unfold natural_push, push32. rewrite map_app. reflexivity. Qed.

Lemma natural_get_eq : forall w i,
  Z.of_nat (natural_get w i) = get32 (map Z.of_nat w) (Z.of_nat i).
Proof.
  intros. unfold natural_get, get32, Znth.
  destruct (Z_lt_dec (Z.of_nat i) 0); [lia|]. rewrite Nat2Z.id.
  symmetry. exact (map_nth Z.of_nat w 0 i).
Qed.

Lemma natural_length_eq : forall xs, Z.of_nat (length xs) = Zlength (map Z.of_nat xs).
Proof. intros. rewrite Zlength_map, Zlength_correct. reflexivity. Qed.

Lemma natural_repeat_eq : forall n x,
  map Z.of_nat (natural_repeat n x) = hash_repeat (Z.of_nat n) (Z.of_nat x).
Proof. intros. unfold natural_repeat, hash_repeat, Zrepeat. rewrite Nat2Z.id, map_repeat. reflexivity. Qed.

Lemma natural_slice_eq : forall bs i j,
  map Z.of_nat (natural_slice bs i j) =
  slice (map Z.of_nat bs) (Z.of_nat i) (Z.of_nat j).
Proof.
  intros. unfold natural_slice, slice. rewrite Z2Nat.inj_sub by lia.
  rewrite !Nat2Z.id, skipn_map, firstn_map. reflexivity.
Qed.

Lemma natural_zip_add : forall s t,
  map Z.of_nat (natural_zip natural_add s t) =
  zip32 sha256_add (map Z.of_nat s) (map Z.of_nat t).
Proof.
  unfold natural_zip, zip32. induction s as [|x s IH]; intros [|y t]; try reflexivity.
  cbn [map combine fst snd]. rewrite natural_add_eq, IH. reflexivity.
Qed.

Lemma natural_tabulate_eq : forall n f g,
  (forall i, Z.of_nat (f i) = g (Z.of_nat i)) ->
  map Z.of_nat (natural_tabulate n f) = tabulate32 (Z.of_nat n) g.
Proof.
  intros n f g H. unfold natural_tabulate, tabulate32.
  rewrite Nat2Z.id, map_map. apply map_ext, H.
Qed.

Lemma natural_fold_eq : forall f g b s,
  (forall w i, map Z.of_nat (f w i) = g (map Z.of_nat w) (Z.of_nat i)) ->
  map Z.of_nat (natural_fold f b s) = fold32 g (map Z.of_nat b) (map Z.of_nat s).
Proof.
  unfold natural_fold, fold32. intros f g b s H. revert b.
  induction s as [|x s IH]; intros b; [reflexivity|].
  cbn [map fold_left]. rewrite IH, H. reflexivity.
Qed.

Lemma natural_loop_eq : forall i j f g s,
  (forall w n, map Z.of_nat (f w n) = g (map Z.of_nat w) (Z.of_nat n)) ->
  map Z.of_nat (natural_loop i j f s) =
  loop32 (Z.of_nat i) (Z.of_nat j) g (map Z.of_nat s).
Proof.
  intros i j f g s H. unfold natural_loop, loop32.
  rewrite Z2Nat.inj_sub by lia. rewrite !Nat2Z.id.
  generalize (j-i). clear j. intros n. revert i s.
  induction n as [|n IH]; intros i s; [reflexivity|].
  cbn [seq fold_left run32]. rewrite IH, H, Nat2Z.inj_succ. reflexivity.
Qed.

(** Keep the Lean literals symbolic, including the 32-bit constants. *)
Local Opaque Lean.nat_of_Nat natural_word natural_add natural_inv natural_shl.
Local Opaque natural_push natural_get natural_loop natural_slice natural_read.
Local Opaque Nat.lxor Nat.land Nat.lor Nat.shiftr.
Local Opaque word32 sha256_add invN shl32 get32 push32 loop32 slice hash_read.

Definition natural_initial := @WaystoneHash_initial nat nat (list nat)
  Lean.nat_of_Nat natural_word [] natural_push.
Definition natural_constants := @WaystoneHash_constants nat nat (list nat)
  Lean.nat_of_Nat natural_word [] natural_push.

Lemma natural_initial_eq : map Z.of_nat natural_initial = hash_initial.
Proof.
  unfold natural_initial, hash_initial, WaystoneHash_initial. cbv beta zeta.
  rewrite !natural_push_eq, !natural_word_eq. reflexivity.
Qed.

Lemma natural_constants_eq : map Z.of_nat natural_constants = hash_constants.
Proof.
  unfold natural_constants, hash_constants, WaystoneHash_constants. cbv beta zeta.
  rewrite !natural_push_eq, !natural_word_eq. reflexivity.
Qed.

Definition natural_extend := @WaystoneHash_extend nat nat (list nat)
  Lean.nat_of_Nat Nat.sub natural_add Nat.lxor Nat.lor Nat.shiftr natural_shl
  natural_push natural_get.

Lemma natural_extend_eq : forall w i,
  map Z.of_nat (natural_extend w i) = nat_extend (map Z.of_nat w) (Z.of_nat i).
Proof.
  intros w i. unfold natural_extend, nat_extend, WaystoneHash_extend, WaystoneHash_rot.
  cbv beta zeta.
  rewrite natural_push_eq, !natural_add_eq, !natural_lxor_eq, !natural_lor_eq,
    !natural_shr_eq, !natural_shl_eq, !natural_get_eq, <- !subN_eq. reflexivity.
Qed.

Lemma natural_loop_seed : forall i j f g a b,
  map Z.of_nat a = b ->
  (forall w n, map Z.of_nat (f w n) = g (map Z.of_nat w) (Z.of_nat n)) ->
  map Z.of_nat (natural_loop i j f a) =
  loop32 (Z.of_nat i) (Z.of_nat j) g b.
Proof. intros. subst b. apply natural_loop_eq. assumption. Qed.

Definition natural_schedule := @WaystoneHash_schedule nat nat (list nat) (list nat)
  Lean.nat_of_Nat Nat.add Nat.sub Nat.mul natural_word natural_add Nat.lxor Nat.lor
  Nat.shiftr natural_shl natural_slice natural_read natural_push natural_get
  natural_tabulate natural_loop.

Lemma natural_schedule_eq : forall bs,
  map Z.of_nat (natural_schedule bs) = nat_schedule (map Z.of_nat bs).
Proof.
  intro bs. unfold natural_schedule, nat_schedule, WaystoneHash_schedule. cbv beta zeta.
  apply natural_loop_seed.
  - apply natural_tabulate_eq. intros i.
    rewrite natural_word_eq, natural_read_eq, natural_slice_eq,
      Nat2Z.inj_add, !Nat2Z.inj_mul. reflexivity.
  - exact natural_extend_eq.
Qed.

Definition natural_round := @WaystoneHash_round nat nat (list nat)
  Lean.nat_of_Nat Nat.sub natural_add Nat.lxor Nat.land Nat.lor natural_inv
  Nat.shiftr natural_shl [] natural_push natural_get.

Lemma natural_round_eq : forall k w v i,
  map Z.of_nat (natural_round k w v i) =
  nat_round (map Z.of_nat k) (map Z.of_nat w) (map Z.of_nat v) (Z.of_nat i).
Proof.
  intros. unfold natural_round, nat_round, WaystoneHash_round, WaystoneHash_rot.
  cbv beta zeta.
  rewrite !natural_push_eq, !natural_add_eq, !natural_lxor_eq,
    !natural_land_eq, !natural_lor_eq, !natural_inv_eq,
    !natural_shr_eq, !natural_shl_eq, !natural_get_eq, <- !subN_eq. reflexivity.
Qed.

Local Opaque WaystoneHash_constants WaystoneHash_round WaystoneHash_schedule.

Definition natural_compress := @WaystoneHash_compress nat nat (list nat) (list nat)
  Lean.nat_of_Nat Nat.add Nat.sub Nat.mul natural_word natural_add Nat.lxor Nat.land
  Nat.lor natural_inv Nat.shiftr natural_shl natural_slice natural_read [] natural_push
  natural_get natural_tabulate natural_zip natural_loop.

Lemma natural_compress_eq : forall s bs,
  map Z.of_nat (natural_compress s bs) = nat_compress (map Z.of_nat s) (map Z.of_nat bs).
Proof.
  intros. unfold natural_compress, nat_compress, WaystoneHash_compress. cbv beta zeta.
  rewrite natural_zip_add. refine (f_equal (zip32 sha256_add (map Z.of_nat s)) _).
  apply natural_loop_eq. intros v i.
  fold natural_round natural_constants natural_schedule.
  rewrite natural_round_eq, natural_constants_eq, natural_schedule_eq. reflexivity.
Qed.

Definition natural_blocks := @WaystoneHash_blocks nat nat (list nat) (list nat)
  Lean.nat_of_Nat Nat.add Nat.sub Nat.mul Nat.div natural_word natural_add Nat.lxor
  Nat.land Nat.lor natural_inv Nat.shiftr natural_shl (@length nat) natural_slice
  natural_read [] natural_push natural_get natural_tabulate natural_zip natural_loop.

Lemma natural_blocks_eq : forall bs,
  map Z.of_nat (natural_blocks bs) = nat_blocks (map Z.of_nat bs).
Proof.
  intro bs. unfold natural_blocks, nat_blocks, WaystoneHash_blocks. cbv beta zeta.
  unfold lit. rewrite <- natural_length_eq, <- Nat2Z.inj_div.
  apply natural_loop_seed.
  - exact natural_initial_eq.
  - intros w i. fold natural_compress.
    rewrite natural_compress_eq, natural_slice_eq, Nat2Z.inj_add, !Nat2Z.inj_mul.
    reflexivity.
Qed.

Definition natural_pad := @WaystoneHash_pad nat (list nat) Lean.nat_of_Nat
  Nat.sub Nat.mul Nat.modulo (@length nat) (@app nat) natural_repeat natural_encode.

Definition integer_pad := @WaystoneHash_pad Z (list Z) lit
  subN Z.mul Z.modulo (@Zlength Z) (@app Z) hash_repeat wide.

Lemma natural_pad_eq : forall bs,
  map Z.of_nat (natural_pad bs) = integer_pad (map Z.of_nat bs).
Proof.
  intros. unfold natural_pad, integer_pad, WaystoneHash_pad. cbv beta zeta.
  rewrite !map_app, !natural_repeat_eq, natural_encode_eq, Nat2Z.inj_mod,
    <- subN_eq, Nat2Z.inj_mod, Nat2Z.inj_mul, natural_length_eq. reflexivity.
Qed.

Theorem natural_digest_eq : forall xs,
  map Z.of_nat (natural_digest xs) = hash_nat_wire (map Z.of_nat xs).
Proof.
  intro xs. unfold natural_digest, hash_nat_wire, WaystoneHash_digest. cbv beta zeta.
  fold natural_blocks natural_pad nat_blocks integer_pad.
  rewrite <- natural_pad_eq, <- natural_blocks_eq.
  apply natural_fold_eq. intros w i. rewrite map_app, natural_encode_eq. reflexivity.
Qed.

Print Assumptions natural_digest_eq.
