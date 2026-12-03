(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* MultiplicativeOrder.v *)
(* ADR-029 Fermat Mathematical Expansion, module 3 (after FermatNumbers.v *)
(* and FermatFactorization.v). Imports FermatNumbers.v, NandFermat.v, *)
(* NandPocklington.v, FermatFactorization.v. *)
(* Constructions: *)
(*   A. The multiplicative order of a modulo a prime divides p - 1 *)
(*      (Fermat little theorem + minimality). *)
(*   B. Order 1 if and only if a = 1 mod p; a nontrivial residue has *)
(*      order > 1. *)
(*   C. Order of a power: the order of a^k divides d, and equals *)
(*      d / gcd(d,k) where d is the order of a. *)
(*   D. The Fermat instance: the order of 2 modulo a prime divisor of *)
(*      F_n is 2^(n+1) (corollary of FermatFactorization.fermat_order). *)
(* The order is carried in the existential form of *)
(* NandPocklington.ord_dvd (a minimal positive d with a^d = 1 mod p and *)
(* d dividing every exponent m with a^m = 1 mod p); this module proves *)
(* the structural theorems about that d and does not restate ord_dvd. *)

Require Import Bool Lia Arith List Nat.
Require Import ZArith Znumtheory Permutation.
Require Import FermatNumbers NandFermat NandPocklington FermatFactorization.

Open Scope Z_scope.

(* A. The order divides p - 1. *)

Lemma ord_dvd_pred : forall (a : Z) (p : Z) (d : nat),
  (2 <= p) -> prime p -> ~ (p | a) ->
  (0 < d)%nat -> (a ^ Z.of_nat d) mod p = 1 ->
  (forall k : nat, (a ^ Z.of_nat k) mod p = 1 -> Nat.divide d k) ->
  Nat.divide d (Z.to_nat (p - 1)).
Proof.
  intros a p d Hp2 Hpr Hna Hd0 Hd Hmin.
  assert (Hflt : (a ^ (p - 1)) mod p = 1) by (apply fermat_little_Z; assumption).
  assert (Hexp : Z.of_nat (Z.to_nat (p - 1)) = p - 1) by (apply Z2Nat.id; lia).
  rewrite <- Hexp in Hflt.
  apply Hmin. exact Hflt.
Qed.

(* B. Order 1. *)

Lemma ord_1_iff : forall (a p : Z),
  (a ^ 1) mod p = 1 <-> a mod p = 1.
Proof.
  intros a p. split.
  - intro H. rewrite Z.pow_1_r in H. exact H.
  - intro H. rewrite Z.pow_1_r. exact H.
Qed.

Lemma ord_gt_1 : forall (a p : Z) (d : nat),
  a mod p <> 1 ->
  (0 < d)%nat -> (a ^ Z.of_nat d) mod p = 1 ->
  (forall k : nat, (a ^ Z.of_nat k) mod p = 1 -> Nat.divide d k) ->
  (1 < d)%nat.
Proof.
  intros a p d Hne Hd0 Hd Hmin.
  destruct d as [|d'].
  - lia.
  - destruct d' as [|d''].
    + exfalso. apply Hne.
      change (Z.of_nat 1) with 1 in Hd.
      rewrite Z.pow_1_r in Hd. exact Hd.
    + lia.
Qed.

(* C. Order of a power. *)

Lemma ord_pow_divides : forall (a p : Z) (d k e : nat),
  (a ^ Z.of_nat d) mod p = 1 ->
  (forall m : nat, (a ^ Z.of_nat m) mod p = 1 -> Nat.divide d m) ->
  ((a ^ Z.of_nat k) ^ Z.of_nat e) mod p = 1 ->
  Nat.divide d (k * e)%nat.
Proof.
  intros a p d k e Hd Hmin Hke.
  apply Hmin.
  rewrite <- Z.pow_mul_r in Hke by lia.
  rewrite <- Nat2Z.inj_mul in Hke.
  exact Hke.
Qed.

Lemma ord_pow_exact : forall (a p : Z) (d k : nat),
  (1 < p) -> (0 < d)%nat -> (0 < k)%nat ->
  (a ^ Z.of_nat d) mod p = 1 ->
  (forall m : nat, (a ^ Z.of_nat m) mod p = 1 -> Nat.divide d m) ->
  exists e : nat, (0 < e)%nat
    /\ ((a ^ Z.of_nat k) ^ Z.of_nat e) mod p = 1
    /\ (forall m : nat, ((a ^ Z.of_nat k) ^ Z.of_nat m) mod p = 1 -> Nat.divide e m)
    /\ e = (d / Nat.gcd d k)%nat.
Proof.
  intros a p d k Hp Hd0 Hk0 Hd Hmin.
  remember (Nat.gcd d k) as g eqn:Eg.
  assert (Hg0 : (0 < g)%nat).
  { destruct g as [|g'].
    - exfalso. destruct (Nat.gcd_divide_l d k) as [c Hc].
      rewrite <- Eg in Hc. simpl in Hc. lia.
    - lia. }
  assert (Hgne : g <> 0%nat) by lia.
  destruct (Nat.gcd_divide_l d k) as [c1 Hc1].
  destruct (Nat.gcd_divide_r d k) as [c2 Hc2].
  rewrite <- Eg in Hc1. rewrite <- Eg in Hc2.
  assert (Hc10 : (0 < c1)%nat).
  { destruct c1 as [|c1']; [ rewrite Hc1 in Hd0; simpl in Hd0; lia | lia ]. }
  assert (Hgcd1 : Nat.gcd c1 c2 = 1%nat).
  { remember (Nat.gcd c1 c2) as c eqn:Ec.
    assert (Hcc1 : Nat.divide c c1) by (rewrite Ec; apply Nat.gcd_divide_l).
    assert (Hcc2 : Nat.divide c c2) by (rewrite Ec; apply Nat.gcd_divide_r).
    destruct Hcc1 as [u Hu]. destruct Hcc2 as [v Hv].
    assert (Hgd : Nat.divide (g * c) d).
    { exists u. rewrite Hc1, Hu. ring. }
    assert (Hgk : Nat.divide (g * c) k).
    { exists v. rewrite Hc2, Hv. ring. }
    pose proof (Nat.gcd_greatest d k (g * c) Hgd Hgk) as Hgg.
    rewrite <- Eg in Hgg.
    destruct Hgg as [w Hw].
    assert (Hwc : 1%nat = (w * c)%nat).
    { apply (proj1 (Nat.mul_cancel_l 1 (w * c)%nat g Hgne)).
      rewrite Nat.mul_1_r. rewrite Hw at 1. ring. }
    apply Nat.divide_1_r. exists w. exact Hwc. }
  assert (Hpowc1 : ((a ^ Z.of_nat k) ^ Z.of_nat c1) mod p = 1).
  { rewrite <- Z.pow_mul_r by lia.
    rewrite <- Nat2Z.inj_mul.
    replace (k * c1)%nat with (d * c2)%nat by (rewrite Hc1, Hc2; ring).
    rewrite Nat2Z.inj_mul.
    rewrite Z.pow_mul_r by lia.
    apply pow1_pow; assumption. }
  destruct (ord_dvd (a ^ Z.of_nat k) p c1 Hp Hc10 Hpowc1)
    as [e [He0 [He1 Hemin]]].
  assert (Hedvd : Nat.divide e c1) by (apply Hemin; exact Hpowc1).
  assert (Hc1e : Nat.divide c1 e).
  { assert (Hae : (a ^ Z.of_nat (k * e)) mod p = 1).
    { rewrite Nat2Z.inj_mul. rewrite Z.pow_mul_r by lia. exact He1. }
    assert (Hdke : Nat.divide d (k * e)%nat) by (apply Hmin; exact Hae).
    destruct Hdke as [m Hm].
    assert (Hce : (c2 * e)%nat = (m * c1)%nat).
    { apply (proj1 (Nat.mul_cancel_l (c2 * e)%nat (m * c1)%nat g Hgne)).
      replace (g * (c2 * e))%nat with (c2 * g * e)%nat by ring.
      replace (g * (m * c1))%nat with (m * (c1 * g))%nat by ring.
      rewrite Hc2 in Hm.
      rewrite Hc1 in Hm.
      exact Hm. }
    apply (Nat.gauss c1 c2 e).
    - exists m. exact Hce.
    - exact Hgcd1. }
  assert (Hec1 : e = c1) by (apply Nat.divide_antisym; assumption).
  exists e. repeat split.
  - exact He0.
  - exact He1.
  - exact Hemin.
  - rewrite Hec1, Hc1. symmetry. apply Nat.div_mul. lia.
Qed.

(* D. The Fermat instance: the order of 2 modulo a prime divisor of F_n. *)

Lemma ord_2_fermat : forall n p,
  prime (Z.of_nat p) -> (Z.of_nat p | fermat n) ->
  exists d : nat, (0 < d)%nat
    /\ (2 ^ Z.of_nat d) mod (Z.of_nat p) = 1
    /\ (forall k : nat, (2 ^ Z.of_nat k) mod (Z.of_nat p) = 1 -> Nat.divide d k)
    /\ d = (2 ^ (n + 1))%nat.
Proof.
  intros n p Hpr Hdiv. apply fermat_order; assumption.
Qed.
