(** Interpret the imported SHA-256 using natural subtraction, including
    the complement of a 32-bit word. Schedule indices start at sixteen.
    Every other subtraction involves a fixed rotation or the padding. *)
From Stdlib Require Import List ZArith Lia.
From LeanImport Require Lean.
Require Import VST.zlist.sublist.
Require Import fv521.Sha256.
Require Import Imported Encoding HashOps HashBridge.
Import ListNotations.
Local Open Scope Z_scope.

Definition subN (x y : Z) := Z.max 0 (x - y).
Definition invN (x : Z) := subN (2 ^ 32 - 1) x.

Lemma subN_eq : forall i j, subN (Z.of_nat i) (Z.of_nat j) = Z.of_nat (i - j).
Proof. intros. symmetry. apply Nat2Z.inj_sub_max. Qed.

Lemma invN_eq : forall x, 0 <= x < 2 ^ 32 -> invN x = inv32 x.
Proof.
  intros x H. unfold invN, subN. rewrite inv32_unsigned, Z.max_r by lia. reflexivity.
Qed.

Definition hash_nat_wire :=
  @WaystoneHash_digest Z Z (list Z) (list Z)
    lit Z.add subN Z.mul Z.div Z.modulo word32 (@id Z)
    sha256_add Z.lxor Z.land Z.lor invN Z.shiftr shl32
    (@Zlength Z) [] (@app Z) hash_repeat slice hash_read wide
    [] push32 get32 tabulate32 zip32 fold32 loop32.

(** Propagate the index or state invariant through the same number of
    iterations on each side. *)
Lemma run32_agree : forall (P : Z -> list Z -> Prop) f g,
  (forall s i, P i s -> f s i = g s i /\ P (i + 1) (g s i)) ->
  forall n i s, P i s ->
  run32 n i f s = run32 n i g s /\ P (i + Z.of_nat n) (run32 n i g s).
Proof.
  intros P f g H. induction n as [|n IH]; intros i s Hs; cbn [run32].
  - rewrite Z.add_0_r. split; [reflexivity | assumption].
  - destruct (H s i Hs) as [E B]. rewrite E.
    replace (i + Z.of_nat (S n)) with (i + 1 + Z.of_nat n) by lia.
    apply IH. assumption.
Qed.

Local Opaque sha256_add Z.lxor Z.lor Z.shiftr Z.land inv32 run32.

Definition nat_extend := @WaystoneHash_extend Z Z (list Z)
  lit subN sha256_add Z.lxor Z.lor Z.shiftr shl32 push32 get32.

Lemma nat_extend_eq : forall w i, 16 <= i -> nat_extend w i = hash_extend w i.
Proof.
  intros w i Hi. unfold nat_extend, hash_extend, WaystoneHash_extend. cbv beta zeta.
  unfold subN. repeat rewrite Z.max_r by (cbv [lit Lean.nat_of_Nat Lean.double Z.of_nat]; lia).
  reflexivity.
Qed.

Definition nat_schedule := @WaystoneHash_schedule Z Z (list Z) (list Z)
  lit Z.add subN Z.mul word32 sha256_add Z.lxor Z.lor Z.shiftr shl32
  slice hash_read push32 get32 tabulate32 loop32.

Lemma nat_schedule_eq : forall bs, nat_schedule bs = hash_schedule bs.
Proof.
  intro bs. unfold nat_schedule, hash_schedule, WaystoneHash_schedule, loop32.
  refine (proj1 (run32_agree (fun i _ => 16 <= i) nat_extend hash_extend
    _ 48 16 _ (Z.le_refl 16))).
  intros w i Hi. split; [apply nat_extend_eq; assumption | lia].
Qed.

Definition nat_round := @WaystoneHash_round Z Z (list Z)
  lit subN sha256_add Z.lxor Z.land Z.lor invN Z.shiftr shl32 [] push32 get32.

Lemma nat_round_eq : forall k w s i, hash_state s ->
  nat_round k w s i = hash_round k w s i /\ hash_state (hash_round k w s i).
Proof.
  intros k w s i Hs. split.
  - destruct Hs as [L B]. unfold nat_round, hash_round, WaystoneHash_round. cbv beta zeta.
    rewrite invN_eq; [reflexivity | exact (Forall_Znth _ s 4 ltac:(lia) B)].
  - rewrite hash_round_eq by assumption. apply hash_round_state. assumption.
Qed.

Local Opaque WaystoneHash_constants WaystoneHash_round WaystoneHash_schedule.

Definition nat_compress := @WaystoneHash_compress Z Z (list Z) (list Z)
  lit Z.add subN Z.mul word32 sha256_add Z.lxor Z.land Z.lor invN Z.shiftr shl32
  slice hash_read [] push32 get32 tabulate32 zip32 loop32.

Lemma nat_compress_eq : forall s bs, hash_state s ->
  nat_compress s bs = hash_compress s bs /\ hash_state (hash_compress s bs).
Proof.
  intros s bs Hs.
  pose proof (run32_agree (fun _ => hash_state) _ _
    (nat_round_eq hash_constants (hash_schedule bs)) 64 0 s Hs) as [E [L _]].
  split.
  - change (zip32 sha256_add s (run32 64 0
      (nat_round hash_constants (nat_schedule bs)) s) = hash_compress s bs).
    rewrite nat_schedule_eq, E. reflexivity.
  - change (hash_state (zip32 sha256_add s (run32 64 0
      (hash_round hash_constants (hash_schedule bs)) s))).
    unfold zip32. split.
    + rewrite Zlength_map, Zlength_combine, L, (proj1 Hs). reflexivity.
    + apply List.Forall_map, Forall_forall. intros xy _. apply sha256_add_range.
Qed.

Definition nat_blocks := @WaystoneHash_blocks Z Z (list Z) (list Z)
  lit Z.add subN Z.mul Z.div word32 sha256_add Z.lxor Z.land Z.lor invN Z.shiftr shl32
  (@Zlength Z) slice hash_read [] push32 get32 tabulate32 zip32 loop32.

Lemma nat_blocks_eq : forall bs, nat_blocks bs = hash_blocks bs.
Proof.
  intro bs. unfold nat_blocks, hash_blocks, WaystoneHash_blocks, loop32.
  refine (proj1 (run32_agree (fun _ => hash_state)
    (fun s i => nat_compress s (slice bs (64*i) (64*i+64)))
    (fun s i => hash_compress s (slice bs (64*i) (64*i+64)))
    _ (Z.to_nat (Zlength bs / 64 - 0)) 0 hash_initial _)).
  - intros. apply nat_compress_eq. assumption.
  - rewrite hash_initial_eq. split; [apply sha256_H0_length | apply sha256_H0_range].
Qed.

Lemma subN_padding : forall n, subN 119 (n mod 64) = 119 - n mod 64.
Proof.
  intro n. unfold subN. apply Z.max_r.
  pose proof (Z.mod_pos_bound n 64 ltac:(lia)). lia.
Qed.

Theorem hash_nat_wire_eq : forall m, hash_nat_wire m = hash_wire m.
Proof.
  intro m.
  change (fold32 (fun out x => out ++ wide (Lean.Nat_of_nat 4) x) []
    (nat_blocks (((m ++ [128]) ++ Zrepeat 0 (subN 119 (Zlength m mod 64) mod 64)) ++
      wide (Lean.Nat_of_nat 8) (8 * Zlength m))) = hash_wire m).
  rewrite subN_padding, nat_blocks_eq. reflexivity.
Qed.

Theorem hash_nat_wire_sha256 : forall m, Forall (fun b => 0 <= b < 256) m ->
    hash_nat_wire m = sha256 m.
Proof. intros. rewrite hash_nat_wire_eq. apply hash_wire_sha256. assumption. Qed.

Print Assumptions hash_nat_wire_eq.
Print Assumptions hash_nat_wire_sha256.
