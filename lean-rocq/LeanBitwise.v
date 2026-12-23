(** The digest uses natural numbers for its words. Check the shift
    counts and the low bit selected at each step of a Boolean operation. *)
From LeanImport Require Lean.
From Stdlib Require Import Arith Lia.
Require Import Concrete LeanNat LeanDivision.

Local Abbreviation val := Lean.nat_of_Nat.
Local Abbreviation suc := Lean.Nat_succ.
Local Abbreviation ze := Lean.Nat_zero.
Local Abbreviation two := (suc (suc ze)).
Local Abbreviation aux := P521_Waystone_Refinement_bitsAux.
Local Abbreviation bits := P521_Waystone_Refinement_bits.

Lemma shiftr_val (x n : Lean.Nat) :
  val (Nat_shiftRight x n) = Nat.shiftr (val x) (val n).
Proof.
  induction n as [|n IH].
  - reflexivity.
  - change (val (Nat_div (Nat_shiftRight x n) two) =
      Nat.div2 (Nat.shiftr (val x) (val n))).
    now rewrite div_val, IH, Nat.div2_div.
Qed.

Lemma shiftl_val (x n : Lean.Nat) :
  val (Nat_shiftLeft x n) = Nat.shiftl (val x) (val n).
Proof.
  revert x. induction n as [|n IH]; intro x.
  - reflexivity.
  - change (val (Nat_shiftLeft (Nat_mul two x) n) = Nat.shiftl (val x) (S (val n))).
    rewrite IH, mul_val, !Nat.shiftl_mul_pow2, Nat.pow_succ_r'.
    change (2 * val x * 2 ^ val n = val x * (2 * 2 ^ val n)). ring.
Qed.

Local Definition encode (b : bool) := if b then Bool_true else Bool_false.
Local Definition choose (b : Bool) (t e : Lean.Nat) :=
  ite Lean.Nat (Lean.eq b Bool_true) (instDecidableEqBool b Bool_true) t e.
Local Definition low (x : Lean.Nat) :=
  Decidable_decide (Lean.eq (Nat_mod x two) (suc ze))
    (instDecidableEqNat (Nat_mod x two) (suc ze)).

Local Lemma low_val x : low x = encode (Nat.testbit (val x) 0).
Proof.
  unfold low. rewrite Nat.bit0_eqb. change 2 with (val two). rewrite <- mod_val.
  destruct (Nat_mod x two) as [|[|r]]; reflexivity.
Qed.

Local Lemma choose_val b t e :
  val (choose (encode b) t e) = if b then val t else val e.
Proof. destruct b; reflexivity. Qed.

(* At each nonzero pair, the least significant result bit is computed
   directly. Higher bits come from halving both operands. *)
Local Lemma bits_spec (f : Bool -> Bool -> Bool) (op : bool -> bool -> bool)
    (ff : op false false = false)
    (map_f : forall a b, f (encode a) (encode b) = encode (op a b))
    (x y : Lean.Nat) (i : nat) :
  Nat.testbit (val (bits f x y)) i =
  op (Nat.testbit (val x) i) (Nat.testbit (val y) i).
Proof.
  enough (H : forall k a b j, val a < val k ->
      Nat.testbit (val (aux f k a b)) j =
      op (Nat.testbit (val a) j) (Nat.testbit (val b) j)).
  { exact (H (suc x) x y i (Nat.lt_succ_diag_r _)). }
  induction k as [|k IH]; intros a b j bound.
  - cbn in bound. lia.
  - destruct a as [|a].
    + change (Nat.testbit (val (choose (f (encode false) (encode true)) b ze)) j =
        op (Nat.testbit 0 j) (Nat.testbit (val b) j)).
      rewrite map_f, choose_val, Nat.bits_0.
      destruct (op false true) eqn:E; cbn [val]; try rewrite Nat.bits_0;
        destruct (Nat.testbit (val b) j); auto.
    + destruct b as [|b].
      * change (Nat.testbit (val (choose (f (encode true) (encode false)) (suc a) ze)) j =
          op (Nat.testbit (val (suc a)) j) (Nat.testbit 0 j)).
        rewrite map_f, choose_val, Nat.bits_0.
        destruct (op true false) eqn:E; change (val ze) with 0; try rewrite (Nat.bits_0 j);
          destruct (Nat.testbit (val (suc a)) j); auto.
      * set (r := aux f k (Nat_div (suc a) two) (Nat_div (suc b) two)).
        change (Nat.testbit (val (choose (f (low (suc a)) (low (suc b)))
          (suc (Nat_add r r)) (Nat_add r r))) j =
          op (Nat.testbit (val (suc a)) j) (Nat.testbit (val (suc b)) j)).
        rewrite !low_val, map_f, choose_val.
        assert (step : forall z : bool,
            (if z then val (suc (Nat_add r r)) else val (Nat_add r r)) =
              2 * val r + Nat.b2n z).
        { destruct z; cbn [val Nat.b2n]; rewrite add_val; lia. }
        rewrite step. destruct j as [|j].
        -- apply Nat.testbit_0_r.
        -- rewrite Nat.testbit_succ_r. unfold r. rewrite IH.
           ++ rewrite !div_val. change (val two) with 2. now rewrite !Nat.div2_bits.
           ++ rewrite div_val. cbn [val] in bound |- *.
              apply Nat.Div0.div_lt_upper_bound; lia.
Qed.

Lemma xor_val (x y : Lean.Nat) :
  val (bits (bne_inst1 Bool (instBEqOfDecidableEq_inst1 Bool instDecidableEqBool)) x y) =
    Nat.lxor (val x) (val y).
Proof.
  apply Nat.bits_inj. intro i. rewrite Nat.lxor_spec.
  apply (bits_spec _ xorb); [reflexivity | intros [] []; reflexivity].
Qed.

Lemma land_val (x y : Lean.Nat) :
  val (bits Bool_and x y) = Nat.land (val x) (val y).
Proof.
  apply Nat.bits_inj. intro i. rewrite Nat.land_spec.
  apply (bits_spec _ andb); [reflexivity | intros [] []; reflexivity].
Qed.

Lemma lor_val (x y : Lean.Nat) :
  val (bits Bool_or x y) = Nat.lor (val x) (val y).
Proof.
  apply Nat.bits_inj. intro i. rewrite Nat.lor_spec.
  apply (bits_spec _ orb); [reflexivity | intros [] []; reflexivity].
Qed.

Print Assumptions xor_val.
Print Assumptions land_val.
Print Assumptions lor_val.
Print Assumptions shiftr_val.
Print Assumptions shiftl_val.
