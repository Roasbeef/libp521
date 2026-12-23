(** Lean implements division and remainder by subtraction. Check the
    zero divisor separately, then relate each iteration to Rocq. *)
From LeanImport Require Lean.
From Stdlib Require Import Arith Lia.
Require Import Concrete LeanNat.

Local Abbreviation val := Lean.nat_of_Nat.
Local Abbreviation suc := Lean.Nat_succ.
Local Abbreviation ze := Lean.Nat_zero.

Lemma ble_val (x y : Lean.Nat) :
  Nat_ble x y = if val x <=? val y then Bool_true else Bool_false.
Proof.
  revert y. induction x as [|x IH]; intros [|y]; try reflexivity.
  exact (IH y).
Qed.

Lemma decLe_val (x y : Lean.Nat) :
  match Nat_decLe x y with
  | Decidable_isTrue _ _ => val x <= val y
  | Decidable_isFalse _ _ => val y < val x
  end.
Proof.
  unfold Nat_decLe.
  generalize (Nat_le_of_ble_eq_true x y) (Nat_not_le_of_not_ble_eq_true x y).
  rewrite ble_val.
  destruct (Nat.leb_spec0 (val x) (val y)); intros; cbn; lia.
Qed.

Print Assumptions decLe_val.

(* Both loops subtract y from x while y fits. The fuel bound is a
   separate Rocq hypothesis because Lean's proof lives in SProp. *)
Lemma divmod_go_val (y : Lean.Nat) (hy : Nat_lt ze y) (pos : 0 < val y)
    (fuel x : Lean.Nat) (bound : val x < val fuel) (hf : Nat_lt x fuel) :
  val (Nat_div_go y hy fuel x hf) = val x / val y /\
  val (Nat_modCore_go y hy fuel x hf) = val x mod val y.
Proof.
  revert x bound hf. induction fuel as [|fuel IH]; intros x bound hf.
  - cbn in bound. lia.
  - change (
      val (dite Lean.Nat (Lean.Nat_le y x) (Nat_decLe y x)
        (fun h => suc (Nat_div_go y hy fuel (Nat_sub x y)
          (Nat_div_rec_fuel_lemma x y fuel hy h hf))) (fun _ => ze)) =
        val x / val y /\
      val (dite Lean.Nat (Lean.Nat_le y x) (Nat_decLe y x)
        (fun h => Nat_modCore_go y hy fuel (Nat_sub x y)
          (Nat_div_rec_fuel_lemma x y fuel hy h hf)) (fun _ => x)) =
        val x mod val y).
    pose proof (decLe_val y x) as cmp.
    destruct (Nat_decLe y x) as [h|h].
    + rewrite Nat.div_small, Nat.mod_small by exact cmp. split; reflexivity.
    + cbn in bound.
      assert (less : val (Nat_sub x y) < val fuel) by (rewrite sub_val; lia).
      specialize (IH (Nat_sub x y) less (Nat_div_rec_fuel_lemma x y fuel hy h hf)).
      destruct IH as [q r].
      change (S (val (Nat_div_go y hy fuel (Nat_sub x y)
        (Nat_div_rec_fuel_lemma x y fuel hy h hf))) = val x / val y /\
        val (Nat_modCore_go y hy fuel (Nat_sub x y)
        (Nat_div_rec_fuel_lemma x y fuel hy h hf)) = val x mod val y).
      rewrite q, r.
      assert (sum : val x = val (Nat_sub x y) + 1 * val y) by (rewrite sub_val; lia).
      rewrite sum, Nat.div_add by lia.
      rewrite Nat.Div0.mod_add, Nat.add_1_r. split; reflexivity.
Qed.
Print Assumptions divmod_go_val.

Lemma divmod_val (x y : Lean.Nat) :
  val (Nat_div x y) = val x / val y /\
  val (Nat_modCore x y) = val x mod val y.
Proof.
  unfold Nat_div, Nat_modCore, Nat_decLt.
  pose proof (decLe_val (suc ze) y) as cmp.
  change (val (dite Lean.Nat (Nat_lt ze y) (Nat_decLe (suc ze) y)
      (fun hy => Nat_div_go y hy (suc x) x (Nat_lt_succ_self x))
      (fun _ => ze)) = val x / val y /\
    val (dite Lean.Nat (Nat_lt ze y) (Nat_decLe (suc ze) y)
      (fun hy => Nat_modCore_go y hy (suc x) x (Nat_lt_succ_self x))
      (fun _ => x)) = val x mod val y).
  destruct (Nat_decLe (suc ze) y) as [h|h].
  - cbn in cmp. assert (z : val y = 0) by lia.
    rewrite z, Nat.div_0_r, Nat.mod_0_r. split; reflexivity.
  - exact (divmod_go_val y h cmp (suc x) x (Nat.lt_succ_diag_r _) (Nat_lt_succ_self x)).
Qed.

Lemma div_val (x y : Lean.Nat) : val (Nat_div x y) = val x / val y.
Proof. exact (proj1 (divmod_val x y)). Qed.

Lemma mod_val (x y : Lean.Nat) : val (Nat_mod x y) = val x mod val y.
Proof.
  destruct x as [|x].
  - change (0 = 0 mod val y). now rewrite Nat.Div0.mod_0_l.
  - change (val (ite Lean.Nat (Lean.Nat_le y (suc x)) (Nat_decLe y (suc x))
      (Nat_modCore (suc x) y) (suc x)) = val (suc x) mod val y).
    pose proof (decLe_val y (suc x)) as cmp.
    destruct (Nat_decLe y (suc x)).
    + symmetry. exact (Nat.mod_small _ _ cmp).
    + exact (proj2 (divmod_val (suc x) y)).
Qed.

Print Assumptions div_val.
Print Assumptions mod_val.
