(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* PepinPrimality.v — ADR-029 Fermat Mathematical Expansion, module 5.
   Pepin's test for Fermat numbers F_n = 2^(2^n) + 1 (n >= 1):
   F_n is prime iff 3^((F_n-1)/2) = -1 mod F_n.
   This module proves the SOUNDNESS direction (the direction the chain
   uses to certify primality): if 3^(2^(2^n - 1)) = -1 mod F_n then F_n
   is prime, via the order of 3: the congruence forces ord(3) = 2^(2^n),
   and every prime divisor q of F_n then satisfies 2^(2^n) | q - 1, so
   q >= F_n, so q = F_n. Plus concrete instances: F_2, F_3, F_4 prime
   (F_0, F_1 prime already in FermatNumbers.v; F_5 composite already in
   FermatFactorization.v). The COMPLETENESS direction (prime F_n implies
   the congruence) is NOT proved here: it needs 3 to be a quadratic
   non-residue mod F_n, i.e. quadratic reciprocity / Euler criterion,
   which is an open obligation, recorded, not assumed. No sorry,
   no Admitted, no axioms. *)

Require Import Bool Lia Arith List Nat.
Require Import ZArith Znumtheory Permutation.
Require Import NandFermat NandPocklington FermatNumbers FermatFactorization
  MultiplicativeOrder EulerTotient.
Import ListNotations.

(* ---------- Section A. nat helpers: powers of 2 ---------- *)

Lemma pow2_pos : forall k, (1 <= 2 ^ k)%nat.
Proof. induction k as [|k IH]; cbn; lia. Qed.

Lemma pow2_pred : forall N, (1 <= N)%nat -> (2 * 2 ^ (N - 1) = 2 ^ N)%nat.
Proof.
  intros N HN. replace N with (S (N - 1))%nat at 2 by lia.
  rewrite Nat.pow_succ_r by lia. reflexivity.
Qed.

Lemma pow2_double : forall n, (2 * 2 ^ (2 ^ n - 1) = 2 ^ (2 ^ n))%nat.
Proof.
  intro n. apply pow2_pred. pose proof (pow2_pos n). lia.
Qed.

Lemma dvd2_cases : forall g, Nat.divide g 2 -> g = 1%nat \/ g = 2%nat.
Proof.
  intros g [c Hc]. destruct c as [|[|[|c']]]; simpl in Hc.
  - discriminate Hc.
  - right. lia.
  - left. lia.
  - destruct g as [|g']; [rewrite Nat.mul_0_r in Hc; discriminate Hc|].
    exfalso.
    assert (Hge : (3 <= S (S (S c')) * S g')%nat).
    { apply (Nat.le_trans _ (S (S (S c'))) _).
      - lia.
      - rewrite <- (Nat.mul_1_r (S (S (S c')))) at 1.
        apply Nat.mul_le_mono_l. lia. }
    lia.
Qed.

Lemma dvd_pow2 : forall d k,
  (0 < d)%nat -> Nat.divide d (2 ^ k)%nat ->
  exists j, (j <= k)%nat /\ d = (2 ^ j)%nat.
Proof.
  intros d k. revert d. induction k as [|k IH]; intros d Hd0 Hdiv.
  - exists 0%nat. split; [lia|].
    simpl in Hdiv. apply Nat.divide_1_r in Hdiv. rewrite Hdiv. reflexivity.
  - rewrite Nat.pow_succ_r in Hdiv by lia.
    destruct (dvd2_cases (Nat.gcd d 2) (Nat.gcd_divide_r d 2)) as [Hg|Hg].
    + assert (Hdiv' : Nat.divide d (2 ^ k)%nat).
      { apply (Nat.gauss d 2 (2 ^ k)); assumption. }
      destruct (IH d Hd0 Hdiv') as [j [Hj Hd]].
      exists j. split; [lia | exact Hd].
    + assert (H2d : Nat.divide 2 d).
      { rewrite <- Hg. apply Nat.gcd_divide_l. }
      destruct H2d as [d' Hd'].
      assert (Hd'0 : (0 < d')%nat).
      { destruct d' as [|d'']; [|lia]. simpl in Hd'. lia. }
      assert (Hdiv' : Nat.divide d' (2 ^ k)%nat).
      { destruct Hdiv as [c Hc]. exists c.
        apply (Nat.mul_cancel_l (2 ^ k) (c * d') 2).
        - lia.
        - rewrite Hc. rewrite Hd'. ring. }
      destruct (IH d' Hd'0 Hdiv') as [j [Hj Hd'']].
      exists (S j). split; [lia|].
      rewrite Hd', Hd''. rewrite Nat.pow_succ_r by lia. ring.
Qed.
