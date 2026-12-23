(** Affine addition can produce negative intermediates. Relate Lean
    integers to Z before reducing a slope modulo the field prime. *)
From LeanImport Require Lean.
From Stdlib Require Import ZArith List Lia.
Require Import Concrete LeanNat LeanDivision.
Require Import fv521.Fe fv521.fe_field fv521.curve.

Local Open Scope Z_scope.
Local Abbreviation val := Lean.nat_of_Nat.
Local Abbreviation suc := Lean.Nat_succ.
Local Abbreviation ze := Lean.Nat_zero.
Local Abbreviation two := (suc (suc ze)).
Local Notation "'nz' x" := (Z.of_nat (val x)) (at level 10, x at level 9).

Definition signed (x : Int) : Z :=
  match x with
  | Int_ofNat n => nz n
  | Int_negSucc n => - (nz n + 1)
  end.

Local Lemma nat_inj (x y : Lean.Nat) : val x = val y -> x = y.
Proof.
  revert y. induction x as [|x IH]; intros [|y] H; try discriminate; try reflexivity.
  f_equal. apply IH. now injection H.
Qed.

Lemma signed_inj (x y : Int) : signed x = signed y -> x = y.
Proof.
  destruct x as [x|x], y as [y|y]; cbn [signed]; intros H; try lia;
    f_equal; apply nat_inj; lia.
Qed.

Lemma signed_cast (n : Lean.Nat) :
  signed (Nat_cast_inst1 Int instNatCastInt n) = nz n.
Proof. reflexivity. Qed.

Local Lemma nz_suc n : nz (suc n) = nz n + 1.
Proof. cbn [val]. lia. Qed.

Local Lemma signed_negOfNat n : signed (Int_negOfNat n) = - nz n.
Proof.
  destruct n; [reflexivity | rewrite nz_suc; reflexivity].
Qed.

Local Lemma signed_neg x : signed (Int_neg x) = - signed x.
Proof.
  destruct x as [n|n].
  - apply signed_negOfNat.
  - change (nz (suc n) = - - (nz n + 1)). rewrite nz_suc. lia.
Qed.

Local Lemma signed_diff x y : signed (Int_subNatNat x y) = nz x - nz y.
Proof.
  change (signed (Int_negOfNat_match_1 (fun _ => Int) (Nat_sub y x)
    (fun _ => Int_ofNat (Nat_sub x y)) Int_negSucc) = nz x - nz y).
  pose proof (sub_val y x) as H.
  destruct (Nat_sub y x) as [|k]; cbn [val] in H.
  - change (nz (Nat_sub x y) = nz x - nz y). rewrite sub_val. lia.
  - change (- (nz k + 1) = nz x - nz y). lia.
Qed.

Local Lemma signed_add x y : signed (Int_add x y) = signed x + signed y.
Proof.
  destruct x as [x|x], y as [y|y]; cbn [signed].
  - change (nz (Nat_add x y) = nz x + nz y). rewrite add_val. lia.
  - change (signed (Int_subNatNat x (suc y)) = nz x + - (nz y + 1)).
    rewrite signed_diff, nz_suc. lia.
  - change (signed (Int_subNatNat y (suc x)) = - (nz x + 1) + nz y).
    rewrite signed_diff, nz_suc. lia.
  - change (- (nz (suc (Nat_add x y)) + 1) = - (nz x + 1) + - (nz y + 1)).
    rewrite nz_suc, add_val. lia.
Qed.

Lemma signed_sub x y : signed (Int_sub x y) = signed x - signed y.
Proof.
  change (signed (Int_add x (Int_neg y)) = signed x - signed y).
  rewrite signed_add, signed_neg. reflexivity.
Qed.

Lemma signed_mul x y : signed (Int_mul x y) = signed x * signed y.
Proof.
  destruct x as [x|x], y as [y|y]; cbn [signed].
  - change (nz (Nat_mul x y) = nz x * nz y). rewrite mul_val, Nat2Z.inj_mul. reflexivity.
  - change (signed (Int_negOfNat (Nat_mul x (suc y))) = nz x * - (nz y + 1)).
    rewrite signed_negOfNat, mul_val, Nat2Z.inj_mul, nz_suc. nia.
  - change (signed (Int_negOfNat (Nat_mul (suc x) y)) = - (nz x + 1) * nz y).
    rewrite signed_negOfNat, mul_val, Nat2Z.inj_mul, nz_suc. nia.
  - change (nz (Nat_mul (suc x) (suc y)) = - (nz x + 1) * - (nz y + 1)).
    rewrite mul_val, Nat2Z.inj_mul, !nz_suc. nia.
Qed.

Lemma signed_emod x y : 0 < signed y ->
  signed (Int_emod x y) = signed x mod signed y.
Proof.
  destruct y as [n|n]; cbn [signed]; intros pos; [|lia].
  destruct x as [m|m].
  - change (nz (Nat_mod m n) = nz m mod nz n).
    rewrite mod_val, Nat2Z.inj_mod. reflexivity.
  - change (signed (Int_subNatNat n (suc (Nat_mod m n))) =
      - (nz m + 1) mod nz n).
    rewrite signed_diff, nz_suc, mod_val, Nat2Z.inj_mod.
    apply Z.mod_unique with (q := - (nz m / nz n) - 1).
    + left. pose proof (Z.mod_pos_bound (nz m) _ pos). lia.
    + pose proof (Z.div_mod (nz m) (nz n) ltac:(lia)). nia.
Qed.

Local Lemma beq_nat x y :
  Nat_beq x y = if Nat.eqb (val x) (val y) then Bool_true else Bool_false.
Proof.
  revert y. induction x as [|x IH]; intros [|y]; try reflexivity.
  exact (IH y).
Qed.

Local Lemma nat_dec x y :
  match instDecidableEqNat x y with
  | Decidable_isTrue _ _ => nz x = nz y
  | Decidable_isFalse _ _ => nz x <> nz y
  end.
Proof.
  unfold instDecidableEqNat, Nat_decEq.
  generalize (Nat_eq_of_beq_eq_true x y) (Nat_ne_of_beq_eq_false x y).
  rewrite beq_nat. destruct (Nat.eqb_spec (val x) (val y)); intros; cbn; lia.
Qed.

Local Lemma int_dec x y :
  match Int_instDecidableEq x y with
  | Decidable_isTrue _ _ => signed x = signed y
  | Decidable_isFalse _ _ => signed x <> signed y
  end.
Proof.
  destruct x as [x|x], y as [y|y];
    cbv beta iota delta [Int_instDecidableEq Int_decEq Int_add_match_1 Int_casesOn Int_recl decEq signed];
    try lia;
    pose proof (nat_dec x y) as H; destruct (instDecidableEqNat x y); cbn; lia.
Qed.

Lemma signed_pow x n : signed (Int_pow x n) = signed x ^ nz n.
Proof.
  destruct x as [m|m].
  - change (nz (Nat_pow m n) = nz m ^ nz n).
    rewrite pow_val, Nat2Z.inj_pow. reflexivity.
  - change (signed (ite Int (Lean.eq (Nat_mod n two) ze)
      (instDecidableEqNat (Nat_mod n two) ze)
      (Int_ofNat (Nat_pow (suc m) n)) (Int_neg (Int_ofNat (Nat_pow (suc m) n)))) =
      (- (nz m + 1)) ^ nz n).
    pose proof (nat_dec (Nat_mod n two) ze) as H.
    pose proof (Z.div_mod (nz n) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (nz n) 2 ltac:(lia)).
    destruct (instDecidableEqNat (Nat_mod n two) ze);
      rewrite mod_val, Nat2Z.inj_mod in H;
      change (nz two) with 2 in H; change (nz ze) with 0 in H.
    + change (signed (Int_neg (Int_ofNat (Nat_pow (suc m) n))) = (- (nz m + 1)) ^ nz n).
      rewrite signed_neg, Z.pow_opp_odd by (exists (nz n / 2); lia).
      cbn [signed]. now rewrite pow_val, Nat2Z.inj_pow, nz_suc.
    + change (nz (Nat_pow (suc m) n) = (- (nz m + 1)) ^ nz n).
      rewrite Z.pow_opp_even by (exists (nz n / 2); lia).
      now rewrite pow_val, Nat2Z.inj_pow, nz_suc.
Qed.

(* Move the power to binary integers before reducing the exponent. *)
Local Lemma B_val : nz P521_B = 2 ^ 521.
Proof.
  change (nz (Nat_pow two (Lean.Nat_of_nat 521)) = 2 ^ 521).
  rewrite pow_val, Nat2Z.inj_pow. reflexivity.
Qed.

Local Opaque P521_B.

Lemma p_val : nz P521_p = p521.
Proof.
  change (nz (Nat_sub P521_B (suc ze)) = p521).
  rewrite sub_val, Nat2Z.inj_sub_max, B_val. reflexivity.
Qed.

Local Opaque P521_p.
Local Lemma exponent_val : nz (Nat_sub P521_p two) = p521 - 2.
Proof. rewrite sub_val, Nat2Z.inj_sub_max, p_val. reflexivity. Qed.

Local Lemma residue_val x :
  signed (Int_emod x (Int_ofNat P521_p)) = signed x mod p521.
Proof.
  rewrite signed_emod; cbn [signed]; rewrite p_val; [reflexivity | apply p521_pos].
Qed.

Lemma signed_cdiv x y :
  signed (P521_Waystone_Refinement_cdiv x y) = fdiv (signed x) (signed y).
Proof.
  change (signed (Int_mul x (Int_emod (Int_pow y (Nat_sub P521_p two))
    (Int_ofNat P521_p))) = fdiv (signed x) (signed y)).
  rewrite signed_mul, residue_val, signed_pow, exponent_val. reflexivity.
Qed.

Print Assumptions signed_cdiv.

Local Abbreviation Raw := P521_Waystone_Integral_Raw.

Definition pt (P : Raw) : point :=
  match P with
  | Option_none_inst1 _ => Inf
  | Option_some_inst1 _ (Prod_mk_inst3 _ _ x y) => Aff (signed x) (signed y)
  end.

Lemma pt_inj (P Q : Raw) : pt P = pt Q -> P = Q.
Proof.
  destruct P as [|[x y]], Q as [|[u v]]; try discriminate; try reflexivity.
  cbn [pt]. intros H. injection H as Hx Hy.
  now rewrite (signed_inj _ _ Hx), (signed_inj _ _ Hy).
Qed.

Lemma pt_aff x y : pt (P521_Waystone_Integral_aff x y) =
  Aff (signed x mod p521) (signed y mod p521).
Proof.
  change (Aff (signed (Int_emod x (Int_ofNat P521_p)))
              (signed (Int_emod y (Int_ofNat P521_p))) =
          Aff (signed x mod p521) (signed y mod p521)).
  now rewrite !residue_val.
Qed.

Local Lemma pt_branch x y (a b : Raw) :
  pt (ite Raw (Lean.eq x y) (Int_instDecidableEq x y) a b) =
  if Z.eqb (signed x) (signed y) then pt a else pt b.
Proof.
  pose proof (int_dec x y) as H. destruct (Int_instDecidableEq x y).
  - rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity.
  - rewrite H, Z.eqb_refl. reflexivity.
Qed.

Lemma pt_ifEq x y a b :
  pt (P521_Waystone_Integral_ifEq x y a b) =
  if feqb (signed x) (signed y) then pt a else pt b.
Proof.
  transitivity (if Z.eqb (signed (Int_emod x (Int_ofNat P521_p)))
                         (signed (Int_emod y (Int_ofNat P521_p)))
                then pt a else pt b).
  - apply pt_branch.
  - rewrite !residue_val. reflexivity.
Qed.

Lemma pt_view z f (g : Z -> Z -> point) P :
  (forall x y, pt (f x y) = g (signed x) (signed y)) ->
  pt (P521_Waystone_Integral_view z f P) =
  match pt P with Inf => pt z | Aff x y => g x y end.
Proof. intros H. destruct P as [|[x y]]; [reflexivity | exact (H x y)]. Qed.

Lemma pt_iter f (g : point -> point) z n :
  (forall P, pt (f P) = g (pt P)) ->
  pt (P521_Waystone_Integral_iter f z n) = Nat.iter (val n) g (pt z).
Proof.
  intros H. induction n as [|n IH]; [reflexivity |].
  change (pt (f (P521_Waystone_Integral_iter f z n)) =
          g (Nat.iter (val n) g (pt z))).
  now rewrite H, IH.
Qed.

Print Assumptions pt_inj.
Print Assumptions pt_aff.
Print Assumptions pt_ifEq.
Print Assumptions pt_view.
Print Assumptions pt_iter.
