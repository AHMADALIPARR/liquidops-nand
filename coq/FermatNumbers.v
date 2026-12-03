(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* FermatNumbers.v — ADR-029 Fermat Mathematical Expansion, module 1.
   Fermat numbers F_n = 2^(2^n) + 1 over binary integers (Z).
   General theorems: positivity, oddness, the product identity
   prod_{k<n} F_k = F_n - 2, coprimality of distinct Fermat numbers,
   concrete values F_0..F_5. Primality of F_2..F_4 is NOT claimed here;
   it is PepinPrimality.v's job (Pepin's test). No unary-nat evaluation
   of large numerals: every value is Z (binary). Reuses NandFermat.v
   (zprod, fold_left_mul, Bezout machinery) and NandPocklington.v
   (prime_5). No sorry, no Admitted, no axioms. *)

Require Import Bool Lia Arith List Nat.
Require Import ZArith Znumtheory Permutation.
Require Import NandFermat NandPocklington.
Import ListNotations.

(* ---------- definition ---------- *)

Definition fermat (n : nat) : Z := (2 ^ Z.of_nat (2 ^ n) + 1)%Z.

(* ---------- positivity and parity ---------- *)

Lemma fermat_gt_1 : forall n, (1 < fermat n)%Z.
Proof.
  intro n. unfold fermat.
  assert (H : (1 <= 2 ^ Z.of_nat (2 ^ n))%Z).
  { rewrite <- (Z.pow_0_r 2) at 1. apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma fermat_odd : forall n, (fermat n mod 2 = 1)%Z.
Proof.
  intro n. unfold fermat.
  assert (Hn : (1 <= 2 ^ n)%nat) by (induction n as [|n IH]; cbn; lia).
  assert (HK : (1 <= Z.of_nat (2 ^ n))%Z) by lia.
  assert (HP : (2 ^ Z.of_nat (2 ^ n) = 2 ^ (Z.of_nat (2 ^ n) - 1) * 2)%Z).
  { replace (Z.of_nat (2 ^ n)) with ((Z.of_nat (2 ^ n) - 1) + 1)%Z at 1 by lia.
    rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. reflexivity. }
  rewrite HP.
  replace (2 ^ (Z.of_nat (2 ^ n) - 1) * 2 + 1)%Z
    with (1 + 2 ^ (Z.of_nat (2 ^ n) - 1) * 2)%Z by ring.
  rewrite Z.mod_add by lia.
  reflexivity.
Qed.

(* ---------- the product identity ---------- *)

Definition fermat_prod (n : nat) : Z := zprod (map fermat (seq 0 n)).

Lemma zprod_app : forall l l' : list Z, zprod (l ++ l') = (zprod l * zprod l')%Z.
Proof.
  intros l l'. unfold zprod.
  rewrite fold_left_app. rewrite fold_left_mul. reflexivity.
Qed.

Lemma fermat_prod_succ : forall n, (fermat_prod (S n) = fermat_prod n * fermat n)%Z.
Proof.
  intro n. unfold fermat_prod.
  rewrite seq_S. rewrite Nat.add_0_l. rewrite map_app. rewrite zprod_app.
  cbn [map zprod fold_left]. rewrite Z.mul_1_l. reflexivity.
Qed.

Lemma fermat_step : forall n, (fermat (S n) - 2 = (fermat n - 2) * fermat n)%Z.
Proof.
  intro n. unfold fermat.
  assert (HK : (Z.of_nat (2 ^ S n) = 2 * Z.of_nat (2 ^ n))%Z).
  { cbn [Nat.pow]. rewrite Nat2Z.inj_mul. reflexivity. }
  rewrite HK.
  assert (HP : (2 ^ (2 * Z.of_nat (2 ^ n))
                = 2 ^ Z.of_nat (2 ^ n) * 2 ^ Z.of_nat (2 ^ n))%Z).
  { replace (2 * Z.of_nat (2 ^ n))%Z with (Z.of_nat (2 ^ n) + Z.of_nat (2 ^ n))%Z by ring.
    rewrite Z.pow_add_r by lia. reflexivity. }
  rewrite HP. ring.
Qed.

Lemma fermat_prod_id : forall n, (fermat_prod n = fermat n - 2)%Z.
Proof.
  induction n as [|n IH].
  - unfold fermat_prod, fermat. vm_compute. reflexivity.
  - rewrite fermat_prod_succ, IH. rewrite <- fermat_step. reflexivity.
Qed.

(* ---------- coprimality of distinct Fermat numbers ---------- *)

Lemma zprod_in_divide : forall (l : list Z) (a : Z), In a l -> (a | zprod l)%Z.
Proof.
  induction l as [|x l IH]; intros a Hin.
  - contradiction.
  - destruct Hin as [->|Hin].
    + unfold zprod. cbn [fold_left]. rewrite fold_left_mul.
      rewrite Z.mul_1_l. apply Z.divide_factor_l.
    + unfold zprod in *. cbn [fold_left] in *.
      rewrite fold_left_mul.
      apply Z.divide_mul_r. exact (IH a Hin).
Qed.

Lemma fermat_coprime_divide : forall m n d, (m < n)%nat ->
  (d | fermat m)%Z -> (d | fermat n)%Z -> (d | 2)%Z.
Proof.
  intros m n d Hmn Hdm Hdn.
  assert (Hprod : (fermat m | fermat n - 2)%Z).
  { rewrite <- fermat_prod_id. apply zprod_in_divide. apply in_map.
    apply in_seq. lia. }
  assert (Hd2 : (d | fermat n - 2)%Z).
  { exact (Z.divide_trans _ _ _ Hdm Hprod). }
  assert (H2 : (d | fermat n - (fermat n - 2))%Z).
  { apply Z.divide_sub_r; assumption. }
  replace (fermat n - (fermat n - 2))%Z with 2%Z in H2 by ring.
  exact H2.
Qed.

(* Bezout coefficients for a Fermat pair: if b = a*K + 2 and
   a = 2*J + 1 then (1 + K*J)*a + (-J)*b = 1. *)
Lemma bezout_fermat_pair : forall (a b K J : Z),
  (b = a * K + 2)%Z -> (a = 2 * J + 1)%Z ->
  ((1 + K * J) * a + (- J) * b = 1)%Z.
Proof.
  intros a b K J Hb Ha. rewrite Hb, Ha. ring.
Qed.

Lemma fermat_coprime : forall m n, (m < n)%nat ->
  Zis_gcd (fermat m) (fermat n) 1.
Proof.
  intros m n Hmn.
  assert (Hprod : (fermat m | fermat n - 2)%Z).
  { rewrite <- fermat_prod_id. apply zprod_in_divide. apply in_map.
    apply in_seq. lia. }
  destruct Hprod as [K HK].
  assert (HK2 : (fermat n = fermat m * K + 2)%Z) by lia.
  assert (Hdm : (fermat m = 2 * (fermat m / 2) + 1)%Z).
  { assert (Hdiv : (fermat m = 2 * (fermat m / 2) + fermat m mod 2)%Z)
      by (apply Z.div_mod; lia).
    rewrite fermat_odd in Hdiv. exact Hdiv. }
  apply bezout_rel_prime.
  apply Bezout_intro with (u := (1 + K * (fermat m / 2))%Z)
                         (v := (- (fermat m / 2))%Z).
  exact (bezout_fermat_pair (fermat m) (fermat n) K (fermat m / 2) HK2 Hdm).
Qed.

(* ---------- concrete values (Z, never unary nat) ---------- *)

Lemma fermat_0 : fermat 0 = 3%Z.
Proof. reflexivity. Qed.

Lemma fermat_1 : fermat 1 = 5%Z.
Proof. reflexivity. Qed.

Lemma fermat_2 : fermat 2 = 17%Z.
Proof. reflexivity. Qed.

Lemma fermat_3 : fermat 3 = 257%Z.
Proof. reflexivity. Qed.

Lemma fermat_4 : fermat 4 = 65537%Z.
Proof. reflexivity. Qed.

Lemma fermat_5 : fermat 5 = 4294967297%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma fermat_0_prime : prime (fermat 0).
Proof. rewrite fermat_0. exact prime_3. Qed.

Lemma fermat_1_prime : prime (fermat 1).
Proof. rewrite fermat_1. exact prime_5. Qed.
