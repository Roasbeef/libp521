(** Interpret the exported SHA-256 over lists of bytes and words. *)
From Stdlib Require Import List ZArith Lia.
From LeanImport Require Lean.
Require Import VST.zlist.sublist.
Require Import fv521.Fe fv521.conv_b66_lemmas fv521.Sha256.
Require Import Imported Encoding WireConstants HashOps.
Import ListNotations.
Local Open Scope Z_scope.

Definition hash_be (width : Lean.Nat) := be_bytes (Lean.nat_of_Nat width).
Definition hash_repeat (n x : Z) := Zrepeat x n.

Definition hash_digest :=
  @WaystoneHash_digest Z Z (list Z) (list Z)
    lit Z.add Z.sub Z.mul Z.div Z.modulo word32 (@id Z)
    sha256_add Z.lxor Z.land Z.lor inv32 Z.shiftr shl32
    (@Zlength Z) [] (@app Z) hash_repeat slice be_val hash_be
    [] push32 get32 tabulate32 zip32 fold32 loop32.

Definition hash_initial := @WaystoneHash_initial Z Z (list Z) lit word32 [] push32.
Definition hash_constants := @WaystoneHash_constants Z Z (list Z) lit word32 [] push32.

(** Check the binary Lean literals before reducing the array pushes.
    Interpreting the constants as unary naturals would be prohibitive. *)
Ltac hash_values t :=
  lazymatch t with
  | @nil Z => constr:(@eq_refl (list Z) [])
  | push32 ?xs (word32 (lit ?n)) =>
      let h := hash_values xs in
      let p := index_of n in
      constr:(f_equal2 push32 h (f_equal word32 (binary_value p)))
  end.

Ltac compare_hash_values :=
  cbv beta zeta;
  match goal with |- ?t = _ =>
    let h := hash_values t in
    refine (eq_trans h _); vm_compute; reflexivity
  end.

Lemma hash_initial_eq : hash_initial = sha256_H0.
Proof. unfold hash_initial, WaystoneHash_initial. compare_hash_values. Qed.

Lemma hash_constants_eq : hash_constants = sha256_K.
Proof. unfold hash_constants, WaystoneHash_constants. compare_hash_values. Qed.

Definition hash_extend := @WaystoneHash_extend Z Z (list Z)
  lit Z.sub sha256_add Z.lxor Z.lor Z.shiftr shl32 push32 get32.

Local Opaque sha256_add Z.lxor Z.lor Z.shiftr Z.land inv32.

Lemma hash_extend_step : forall w, hash_extend w (Zlength w) = w ++ [sha256_W_next w].
Proof.
  intro w. unfold sha256_W_next.
  change (w ++ [sha256_add
    (sha256_add (sha256_add (Znth (Zlength w - 16) w) (sigma0 (Znth (Zlength w - 15) w)))
      (Znth (Zlength w - 7) w)) (sigma1 (Znth (Zlength w - 2) w))] = w ++ [sha256_W_next w]).
  rewrite add32_reverse. reflexivity.
Qed.

Lemma hash_extend_eq : forall n w,
  run32 n (Zlength w) hash_extend w = sha256_W_extend n w.
Proof.
  induction n as [|n IH]; intros w; [reflexivity|].
  cbn [run32 sha256_W_extend]. rewrite hash_extend_step, <- IH.
  rewrite Zlength_app, Zlength_cons, Zlength_nil. reflexivity.
Qed.

Definition hash_schedule := @WaystoneHash_schedule Z Z (list Z) (list Z)
  lit Z.add Z.sub Z.mul word32 sha256_add Z.lxor Z.lor Z.shiftr shl32
  slice be_val push32 get32 tabulate32 loop32.

Lemma hash_schedule_eq : forall bs, Forall (fun b => 0 <= b < 256) bs ->
    hash_schedule bs = sha256_schedule bs.
Proof.
  intros bs Hbs.
  change (run32 48 16 hash_extend
    (map (fun j => word32 (be_val (slice bs (4 * Z.of_nat j) (4 * Z.of_nat j + 4))))
      (seq 0 16)) = sha256_schedule bs).
  rewrite read32 by assumption.
  change (run32 48 16 hash_extend (sha256_words 16 bs) = sha256_schedule bs).
  unfold sha256_schedule. rewrite <- hash_extend_eq, words32_length. reflexivity.
Qed.

Definition hash_round := @WaystoneHash_round Z Z (list Z)
  lit Z.sub sha256_add Z.lxor Z.land Z.lor inv32 Z.shiftr shl32
  [] push32 get32.

Definition hash_state (s : list Z) :=
  Zlength s = 8 /\ Forall (fun x => 0 <= x < 2 ^ 32) s.

Lemma hash_round_eq : forall k w s i, hash_state s ->
  hash_round k w s i = sha256_round s (Znth i k, Znth i w).
Proof.
  intros k w s i [L B].
  do 8 (destruct s as [|? s]; [rewrite ?Zlength_cons, Zlength_nil in L; lia|]).
  destruct s as [|x s]; [|rewrite !Zlength_cons in L; pose proof (Zlength_nonneg s); lia].
  repeat rewrite Forall_cons_iff in B.
  unfold hash_round, WaystoneHash_round. cbv beta zeta.
  rewrite maj32, inv32_mask by (cbn [get32 Znth]; tauto).
  reflexivity.
Qed.

Lemma hash_round_state : forall s kw, hash_state s -> hash_state (sha256_round s kw).
Proof.
  intros s kw [L B]. split; [rewrite sha256_round_length; assumption|].
  do 8 (destruct s as [|? s]; [rewrite ?Zlength_cons, Zlength_nil in L; lia|]).
  destruct s as [|x s]; [|rewrite !Zlength_cons in L; pose proof (Zlength_nonneg s); lia].
  cbn [sha256_round]. repeat rewrite Forall_cons_iff in *.
  repeat first [apply sha256_add_range | tauto | split].
Qed.

Lemma hash_suffix : forall (xs : list Z) i, 0 <= i < Zlength xs ->
  skipn (Z.to_nat i) xs = Znth i xs :: skipn (Z.to_nat (i + 1)) xs.
Proof.
  intros xs i Hi. rewrite Z2Nat.inj_add by lia. rewrite <- skipn_skipn.
  replace (Znth i xs) with (Znth 0 (skipn (Z.to_nat i) xs)) by
    (rewrite Znth_skipn by lia; reflexivity).
  assert (0 < Zlength (skipn (Z.to_nat i) xs)) by (rewrite Zlength_skipn; lia).
  destruct (skipn (Z.to_nat i) xs); [rewrite Zlength_nil in H; lia|reflexivity].
Qed.

Lemma hash_rounds_eq : forall n i k w s,
  0 <= i -> Zlength k = i + Z.of_nat n -> Zlength w = i + Z.of_nat n ->
  hash_state s ->
  run32 n i (hash_round k w) s =
  fold_left sha256_round (combine (skipn (Z.to_nat i) k) (skipn (Z.to_nat i) w)) s.
Proof.
  induction n as [|n IH]; intros i k w s Hi Hk Hw Hs.
  - replace (Z.to_nat i) with (length k) by (rewrite Zlength_correct in Hk; lia).
    rewrite skipn_all. reflexivity.
  - rewrite (hash_suffix k i), (hash_suffix w i) by lia.
    cbn [combine fold_left run32]. rewrite hash_round_eq by assumption.
    apply IH; try lia. apply hash_round_state. assumption.
Qed.

Local Opaque run32 WaystoneHash_constants WaystoneHash_round WaystoneHash_schedule.

Definition hash_compress := @WaystoneHash_compress Z Z (list Z) (list Z)
  lit Z.add Z.sub Z.mul word32 sha256_add Z.lxor Z.land Z.lor inv32 Z.shiftr shl32
  slice be_val [] push32 get32 tabulate32 zip32 loop32.

Lemma hash_compress_eq : forall s bs, hash_state s ->
  Forall (fun b => 0 <= b < 256) bs -> hash_compress s bs = sha256_compress s bs.
Proof.
  intros s bs Hs Hbs.
  change (zip32 sha256_add s
    (run32 64 0 (hash_round hash_constants (hash_schedule bs)) s) = sha256_compress s bs).
  rewrite hash_schedule_eq, hash_constants_eq by assumption.
  rewrite hash_rounds_eq; [reflexivity | lia | reflexivity | apply schedule32_length | assumption].
Qed.

Definition hash_pad := @WaystoneHash_pad Z (list Z) lit Z.sub Z.mul Z.modulo
  (@Zlength Z) (@app Z) hash_repeat hash_be.

Lemma hash_pad_eq : forall m, hash_pad m = sha256_pad m.
Proof.
  intro m.
  change (((m ++ [128]) ++ Zrepeat 0 ((119 - Zlength m mod 64) mod 64)) ++
    be_bytes 8 (8 * Zlength m) = sha256_pad m).
  rewrite pad32_zeros, <- !app_assoc. reflexivity.
Qed.

Definition hash_blocks := @WaystoneHash_blocks Z Z (list Z) (list Z)
  lit Z.add Z.sub Z.mul Z.div word32 sha256_add Z.lxor Z.land Z.lor inv32 Z.shiftr shl32
  (@Zlength Z) slice be_val [] push32 get32 tabulate32 zip32 loop32.

Lemma hash_blocks_n_eq : forall n i s bs, 0 <= i -> hash_state s ->
  Forall (fun b => 0 <= b < 256) bs ->
  run32 n i (fun t j => hash_compress t (slice bs (64*j) (64*j + 64))) s =
  sha256_blocks_n n s (skipn (Z.to_nat (64*i)) bs).
Proof.
  induction n as [|n IH]; intros i s bs Hi Hs Hbs; [reflexivity|].
  cbn [run32 sha256_blocks_n].
  rewrite hash_compress_eq by (first [assumption | apply Forall_firstn, Forall_skipn, Hbs]).
  rewrite IH by (first [lia | assumption |
    split; [rewrite sha256_compress_length; apply Hs | apply sha256_compress_range]]).
  unfold slice at 1. replace (64*i + 64 - 64*i) with 64 by lia.
  rewrite skipn_skipn. replace (Z.to_nat (64*i) + 64)%nat with (Z.to_nat (64*(i+1))) by lia.
  reflexivity.
Qed.

Lemma hash_blocks_eq : forall bs, Forall (fun b => 0 <= b < 256) bs ->
    hash_blocks bs = sha256_blocks sha256_H0 bs.
Proof.
  intros bs Hbs.
  change (run32 (Z.to_nat (Zlength bs / 64 - 0)) 0
    (fun s j => hash_compress s (slice bs (64*j) (64*j+64))) hash_initial =
    sha256_blocks sha256_H0 bs).
  rewrite Z.sub_0_r, hash_initial_eq.
  apply hash_blocks_n_eq; [lia | split; [apply sha256_H0_length | apply sha256_H0_range] |
    assumption].
Qed.

Lemma hash_output : forall s acc,
  fold32 (fun out x => out ++ be_bytes 4 x) acc s =
  acc ++ flat_map (be_bytes 4) s.
Proof.
  induction s as [|x s IH]; intros acc.
  - rewrite app_nil_r. reflexivity.
  - unfold fold32 in *. cbn [fold_left flat_map]. rewrite IH, app_assoc. reflexivity.
Qed.

(** Both implementations store the bit length in eight bytes. Neither
    side of this equality needs a bound on the number of input bytes. *)
Theorem hash_digest_eq : forall m, Forall (fun b => 0 <= b < 256) m ->
    hash_digest m = sha256 m.
Proof.
  intros m Hm.
  change (fold32 (fun out x => out ++ be_bytes 4 x) [] (hash_blocks (hash_pad m)) =
    sha256 m).
  rewrite hash_pad_eq, hash_blocks_eq by (apply pad32_range; assumption).
  rewrite hash_output. reflexivity.
Qed.

Print Assumptions inv32_unsigned.
Print Assumptions hash_digest_eq.
(** The same imported hash with the wire codec as both integer
    conversions. Only the four and eight byte widths occur. *)
Definition hash_read := @WaystoneWire_readInt Z (list Z) lit Z.add Z.mul
  (fun f z bs => fold_left f bs z).

Definition hash_wire :=
  @WaystoneHash_digest Z Z (list Z) (list Z)
    lit Z.add Z.sub Z.mul Z.div Z.modulo word32 (@id Z)
    sha256_add Z.lxor Z.land Z.lor inv32 Z.shiftr shl32
    (@Zlength Z) [] (@app Z) hash_repeat slice hash_read wide
    [] push32 get32 tabulate32 zip32 fold32 loop32.

Lemma hash_read_eq : forall bs, hash_read bs = be_val bs.
Proof. reflexivity. Qed.

Lemma hash_wire_output : forall s acc,
  fold32 (fun out x => out ++ wide (Lean.Nat_of_nat 4) x) acc s =
  fold32 (fun out x => out ++ be_bytes 4 x) acc s.
Proof.
  induction s as [|x s IH]; intros acc; [reflexivity|].
  unfold fold32 in *. cbn [fold_left]. rewrite wide_bytes. apply IH.
Qed.

Theorem hash_wire_eq : forall m, hash_wire m = hash_digest m.
Proof.
  intro m.
  change (fold32 (fun out x => out ++ wide (Lean.Nat_of_nat 4) x) []
    (hash_blocks (((m ++ [128]) ++ Zrepeat 0 ((119 - Zlength m mod 64) mod 64)) ++
      wide (Lean.Nat_of_nat 8) (8 * Zlength m))) = hash_digest m).
  rewrite hash_wire_output, wide_bytes. reflexivity.
Qed.

Theorem hash_wire_sha256 : forall m, Forall (fun b => 0 <= b < 256) m ->
    hash_wire m = sha256 m.
Proof. intros. rewrite hash_wire_eq. apply hash_digest_eq. assumption. Qed.

Print Assumptions hash_wire_eq.
Print Assumptions hash_wire_sha256.
