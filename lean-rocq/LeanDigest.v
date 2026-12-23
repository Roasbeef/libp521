(** First check each word and list primitive. Then follow the same
    input through padding, message expansion, compression and output. *)
From Stdlib Require Import List PeanoNat.
From LeanImport Require Lean.
Require Import NatDigest Concrete LeanNat LeanDivision LeanBitwise LeanLists LeanWire.
Import ListNotations.

Local Abbreviation N := Lean.Nat.
Local Abbreviation val := Lean.nat_of_Nat.
Local Abbreviation words := (List_inst1 N).
Local Abbreviation lit := (@Datatypes.id N).
Local Abbreviation empty := (List_nil_inst1 N).
Local Abbreviation cat := (List_append_inst1 N).
Local Abbreviation len := (List_length_inst1 N).
Local Abbreviation rep := (List_replicate_inst1 N).
Local Abbreviation zip := (List_zipWith_inst7 N N N).
Local Abbreviation loop := P521_Waystone_ListHash_loop.
Local Abbreviation foldl := (List_foldl_inst3 words N).
Local Abbreviation bits := P521_Waystone_Refinement_bits.
Local Abbreviation lxor := (bits (bne_inst1 Bool (instBEqOfDecidableEq_inst1 Bool instDecidableEqBool))).
Local Abbreviation land := (bits Bool_and).
Local Abbreviation lor := (bits Bool_or).

Definition lean_modulus := Nat_pow (Lean.Nat_of_nat 2) (Lean.Nat_of_nat 32).
Definition lean_word (x : N) := Nat_mod x lean_modulus.
Definition lean_add (x y : N) := lean_word (Nat_add x y).
Definition lean_inv (x : N) := Nat_sub (Nat_sub lean_modulus (Lean.Nat_of_nat 1)) x.
Definition lean_shl (x n : N) := lean_word (Nat_shiftLeft x n).
Definition lean_slice (xs : words) (i j : N) :=
  List_take_inst1 N (Nat_sub j i) (List_drop_inst1 N i xs).
Definition lean_push (xs : words) (x : N) := cat xs (List_cons_inst1 N x empty).
Definition lean_get (xs : words) (i : N) :=
  Option_getD_inst1 N (List_head__q_inst1 N (List_drop_inst1 N i xs)) Lean.Nat_zero.
Definition lean_tabulate (n : N) (f : N -> N) :=
  List_map_inst3 N N f (List_range n).

Definition lean_digest := @WaystoneHash_digest N N words words
  lit Nat_add Nat_sub Nat_mul Nat_div Nat_mod lean_word lit lean_add lxor land lor
  lean_inv Nat_shiftRight lean_shl len empty cat rep lean_slice lean_read lean_encode
  empty lean_push lean_get lean_tabulate zip foldl loop.

Local Opaque Nat.pow Nat.modulo Nat.shiftl Lean.nat_of_Nat.

Lemma lean_modulus_eq : val lean_modulus = 2^32.
Proof. unfold lean_modulus. now rewrite pow_val, !Lean.nat2Natid. Qed.

Lemma lean_word_eq x : val (lean_word x) = natural_word (val x).
Proof. unfold lean_word, natural_word. now rewrite mod_val, lean_modulus_eq. Qed.

Lemma lean_add_eq x y : val (lean_add x y) = natural_add (val x) (val y).
Proof. unfold lean_add, natural_add. now rewrite lean_word_eq, add_val. Qed.

Lemma lean_inv_eq x : val (lean_inv x) = natural_inv (val x).
Proof. unfold lean_inv, natural_inv. now rewrite !sub_val, lean_modulus_eq, Lean.nat2Natid. Qed.

Lemma lean_shl_eq x n : val (lean_shl x n) = natural_shl (val x) (val n).
Proof. unfold lean_shl, natural_shl. now rewrite lean_word_eq, shiftl_val. Qed.

Lemma lean_slice_eq xs i j :
    values (lean_slice xs i j) = natural_slice (values xs) (val i) (val j).
Proof. unfold lean_slice. now rewrite take_val, drop_val, sub_val. Qed.

Lemma lean_push_eq xs x : values (lean_push xs x) = natural_push (values xs) (val x).
Proof. unfold lean_push. now rewrite append_val. Qed.

Lemma lean_get_eq xs i : val (lean_get xs i) = natural_get (values xs) (val i).
Proof. exact (lookup_val xs i). Qed.

(* Compare the digest functions without evaluating the hash. *)
Local Opaque WaystoneHash_digest Nat_mod Nat_pow Nat_sub Nat_add Nat_shiftLeft.
Local Opaque Nat_shiftRight List_append_inst1 List_foldl_inst3 P521_Waystone_Refinement_bits.
Lemma lean_digest_arg :
  lean_digest = ltac:(
    let t := eval cbv beta zeta delta
      [P521_Waystone_Refinement_concrete WaystoneDecision_accepts] in
        P521_Waystone_Refinement_concrete in
    lazymatch t with ?head ?digest => exact digest end).
Proof.
  cbv beta zeta delta [lean_digest lean_word lean_add lean_inv lean_shl
    lean_modulus lean_get lean_push lean_tabulate lean_slice lean_encode lean_read].
  reflexivity.
Qed.
Local Transparent WaystoneHash_digest.

Lemma lean_loop_eq i j f g a b :
    values a = b ->
    (forall w n, values (f w n) = g (values w) (val n)) ->
    values (loop i j f a) = natural_loop (val i) (val j) g b.
Proof.
  intros H step. apply (loop_rel (fun x y => values x = y)); [|exact H].
  intros x y n E. subst y. apply step.
Qed.

(* The large constants on each side denote the same Lean numerals. *)
Local Opaque lean_word lean_add lean_inv lean_shl lean_get lean_push lean_slice.
Local Opaque natural_word natural_add natural_inv natural_shl natural_get natural_push natural_slice.
Local Opaque lean_encode lean_read natural_encode natural_read.
Local Opaque Nat.lxor Nat.land Nat.lor Nat.shiftr Nat.div Nat.sub Nat.mul Nat.add.
Local Opaque P521_Waystone_ListHash_loop natural_loop.

Definition lean_initial := @WaystoneHash_initial N N words lit lean_word empty lean_push.
Definition lean_constants := @WaystoneHash_constants N N words lit lean_word empty lean_push.

Lemma lean_initial_eq : values lean_initial = natural_initial.
Proof.
  unfold lean_initial, natural_initial, WaystoneHash_initial, Imported.WaystoneHash_initial.
  cbv beta zeta. rewrite !lean_push_eq, !lean_word_eq. reflexivity.
Qed.

Lemma lean_constants_eq : values lean_constants = natural_constants.
Proof.
  unfold lean_constants, natural_constants, WaystoneHash_constants, Imported.WaystoneHash_constants.
  cbv beta zeta. rewrite !lean_push_eq, !lean_word_eq. reflexivity.
Qed.

Definition lean_extend := @WaystoneHash_extend N N words
  lit Nat_sub lean_add lxor lor Nat_shiftRight lean_shl lean_push lean_get.

Lemma lean_extend_eq w i :
    values (lean_extend w i) = natural_extend (values w) (val i).
Proof.
  unfold lean_extend, natural_extend, WaystoneHash_extend, Imported.WaystoneHash_extend,
    WaystoneHash_rot, Imported.WaystoneHash_rot.
  cbv beta zeta.
  rewrite lean_push_eq, !lean_add_eq, !xor_val, !lor_val,
    !shiftr_val, !lean_shl_eq, !lean_get_eq, !sub_val. reflexivity.
Qed.

Definition lean_schedule := @WaystoneHash_schedule N N words words
  lit Nat_add Nat_sub Nat_mul lean_word lean_add lxor lor Nat_shiftRight lean_shl
  lean_slice lean_read lean_push lean_get lean_tabulate loop.

Lemma lean_schedule_eq bs : values (lean_schedule bs) = natural_schedule (values bs).
Proof.
  unfold lean_schedule, natural_schedule, WaystoneHash_schedule, Imported.WaystoneHash_schedule.
  cbv beta zeta. apply lean_loop_eq.
  - unfold lean_tabulate, natural_tabulate. apply tabulate_val. intro i.
    rewrite lean_word_eq, lean_read_eq, lean_slice_eq, add_val, !mul_val. reflexivity.
  - exact lean_extend_eq.
Qed.

Definition lean_round := @WaystoneHash_round N N words
  lit Nat_sub lean_add lxor land lor lean_inv Nat_shiftRight lean_shl empty lean_push lean_get.

Lemma lean_round_eq k w v i :
    values (lean_round k w v i) = natural_round (values k) (values w) (values v) (val i).
Proof.
  unfold lean_round, natural_round, WaystoneHash_round, Imported.WaystoneHash_round,
    WaystoneHash_rot, Imported.WaystoneHash_rot.
  cbv beta zeta.
  rewrite !lean_push_eq, !lean_add_eq, !xor_val, !land_val, !lor_val, !lean_inv_eq,
    !shiftr_val, !lean_shl_eq, !lean_get_eq, !sub_val. reflexivity.
Qed.

Local Opaque WaystoneHash_constants WaystoneHash_round WaystoneHash_schedule.
Local Opaque Imported.WaystoneHash_constants Imported.WaystoneHash_round Imported.WaystoneHash_schedule.

Definition lean_compress := @WaystoneHash_compress N N words words
  lit Nat_add Nat_sub Nat_mul lean_word lean_add lxor land lor lean_inv Nat_shiftRight
  lean_shl lean_slice lean_read empty lean_push lean_get lean_tabulate zip loop.

Lemma lean_zip_add s t :
  values (zip lean_add s t) = natural_zip natural_add (values s) (values t).
Proof. exact (zipWith_val lean_add natural_add lean_add_eq s t). Qed.

Lemma lean_compress_eq s bs :
    values (lean_compress s bs) = natural_compress (values s) (values bs).
Proof.
  unfold lean_compress, natural_compress, WaystoneHash_compress, Imported.WaystoneHash_compress.
  cbv beta zeta.
  rewrite lean_zip_add. refine (f_equal (natural_zip natural_add (values s)) _).
  apply lean_loop_eq; [reflexivity|]. intros v i.
  fold lean_round lean_constants lean_schedule.
  rewrite lean_round_eq, lean_constants_eq, lean_schedule_eq. reflexivity.
Qed.

Definition lean_blocks := @WaystoneHash_blocks N N words words
  lit Nat_add Nat_sub Nat_mul Nat_div lean_word lean_add lxor land lor lean_inv Nat_shiftRight
  lean_shl len lean_slice lean_read empty lean_push lean_get lean_tabulate zip loop.

Lemma lean_blocks_eq bs : values (lean_blocks bs) = natural_blocks (values bs).
Proof.
  unfold lean_blocks, natural_blocks, WaystoneHash_blocks, Imported.WaystoneHash_blocks.
  cbv beta zeta.
  rewrite <- length_val, <- div_val.
  apply lean_loop_eq.
  - exact lean_initial_eq.
  - intros w i. fold lean_compress.
    rewrite lean_compress_eq, lean_slice_eq, add_val, !mul_val. reflexivity.
Qed.

Definition lean_pad := @WaystoneHash_pad N words lit
  Nat_sub Nat_mul Nat_mod len cat rep lean_encode.

Lemma lean_pad_eq bs : values (lean_pad bs) = natural_pad (values bs).
Proof.
  unfold lean_pad, natural_pad, WaystoneHash_pad, Imported.WaystoneHash_pad.
  cbv beta zeta.
  rewrite !append_val, !replicate_val, lean_encode_eq, mod_val, sub_val, mod_val,
    mul_val, !length_val. reflexivity.
Qed.

Theorem lean_digest_eq : forall xs,
    values (lean_digest xs) = natural_digest (values xs).
Proof.
  intro xs. unfold lean_digest, natural_digest, WaystoneHash_digest, Imported.WaystoneHash_digest.
  cbv beta zeta.
  fold lean_blocks lean_pad natural_blocks natural_pad.
  rewrite <- lean_pad_eq, <- lean_blocks_eq.
  apply (foldl_rel (fun a b => values a = b)); [|reflexivity].
  intros a b x H. rewrite append_val, lean_encode_eq, H. reflexivity.
Qed.

Print Assumptions lean_digest_arg.
Print Assumptions lean_digest_eq.
