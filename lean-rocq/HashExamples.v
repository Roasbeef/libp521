(** Replay the one, two and eleven block test vectors through the imported digest. *)
From Stdlib Require Import List ZArith Lia String Ascii.

Require Import fv521.Fe fv521.Sha256 HashBridge.
Import ListNotations.
Local Open Scope Z_scope.

Lemma hash_ascii_range : forall str, Forall (fun x => 0 <= x < 256) (sha256_ascii str).
Proof.
  intro str. apply Forall_map, Forall_forall.
  intros c _. pose proof (nat_ascii_bounded c). lia.
Qed.

Example hash_abc : be_val (hash_wire (sha256_ascii "abc")) =
  0xba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad.
Proof. rewrite hash_wire_sha256 by apply hash_ascii_range. exact sha256_test_abc. Qed.

Example hash_448 : be_val (hash_wire (sha256_ascii
    "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) =
  0x248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1.
Proof. rewrite hash_wire_sha256 by apply hash_ascii_range. exact sha256_test_448. Qed.

Example hash_640 : be_val (hash_wire (List.concat (repeat (sha256_ascii "01234567") 80))) =
  0x594847328451bdfa85056225462cc1d867d877fb388df0ce35f25ab5562bfbb5.
Proof.
  rewrite hash_wire_sha256; [exact sha256_test_640|].
  apply Forall_concat, Forall_forall. intros x H. apply repeat_spec in H. subst. apply hash_ascii_range.
Qed.
